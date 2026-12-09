-- Prove2me | solution 1 for PPSLattice.ppsHybrid56_lwe_coupling
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:51:53.51865+00:00
-- url     : https://prove2.me/submissions/5df2bc5a-e5a6-4a5f-9f5b-3daba3b4ed60

import Definitions.hex_d2.hex_9f.Def_PPSLattice_Hybrid56LWEReduction
import Definitions.hex_43.hex_59.Def_PPSLattice_FigureNoiseHybrids

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PPSLattice

private theorem map_apply_at_of_injective {α β : Type} (f : α → β) (p : PMF α)
    (h : Function.Injective f) (a : α) :
    (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hb
    exact if_neg (fun he => hb (h he).symm)

theorem map_uniformOfFintype_equiv {α β : Type}
    [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [map_apply_at_of_injective _ _ e.injective,
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply, Fintype.card_congr e]

theorem iidVec_uniformOfFintype {α : Type} [Fintype α] [Nonempty α] (n : ℕ) :
    iidVec (PMF.uniformOfFintype α) n = PMF.uniformOfFintype (Fin n → α) := by
  classical
  induction n with
  | zero =>
    ext w
    simp [iidVec, PMF.pure_apply, PMF.uniformOfFintype_apply, Subsingleton.elim w Fin.elim0]
  | succ n ih =>
    ext w
    rw [iidVec, PMF.bind_apply, tsum_eq_single (w 0)]
    · have hc : Function.Injective (Fin.cons (α := fun _ : Fin (n+1) => α) (w 0) : (Fin n → α) → Fin (n+1) → α) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm :
          ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons (w 0))) w =
            iidVec (PMF.uniformOfFintype α) n (Fin.tail w) := by
        conv_lhs => rw [← Fin.cons_self_tail w]
        exact map_apply_at_of_injective _ _ hc _
      rw [hm, ih, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
        PMF.uniformOfFintype_apply]
      simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ]
      simp only [Nat.cast_mul, Nat.cast_pow]
      rw [ENNReal.mul_inv] <;> simp [mul_comm]
    · intro a ha
      have hz : ((iidVec (PMF.uniformOfFintype α) n).map (Fin.cons a)) w = 0 := by
        apply (PMF.apply_eq_zero_iff _ _).mpr
        intro hw
        obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
        apply ha
        simpa only [Fin.cons_zero] using congrFun hv 0
      rw [hz, mul_zero]

theorem uniformZq_is_uniform (q : ℕ) [NeZero q] :
    uniformZq q = PMF.uniformOfFintype (ZMod q) := by
  classical
  have hn : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero (NeZero.ne q))⟩
  ext a
  rw [uniformZq, MinSumClust.unifOr, dif_pos hn, PMF.map_apply,
    tsum_eq_single a.val]
  · simp [PMF.uniformOfFinset_apply, ZMod.val_lt a,
      PMF.uniformOfFintype_apply, ZMod.card]
  · intro b hb
    by_cases h : b < q
    · apply if_neg
      intro he
      apply hb
      rw [he, ZMod.val_natCast_of_lt h]
    · simp [PMF.uniformOfFinset_apply, h]

theorem uniformMat_is_uniform (q n m : ℕ) [NeZero q] :
    uniformMat q n m = PMF.uniformOfFintype (Matrix (Fin n) (Fin m) (ZMod q)) := by
  unfold uniformMat
  rw [uniformZq_is_uniform, iidVec_uniformOfFintype, iidVec_uniformOfFintype]
  exact map_uniformOfFintype_equiv Matrix.of


end PPSLattice

namespace PPSLattice

private theorem fixedBits_succ (w n : ℕ) :
    AvoidPlast.fixedBits (w + 1) n = n.testBit 0 :: AvoidPlast.fixedBits w (n/2) := by
  simp [AvoidPlast.fixedBits, List.range_succ_eq_map, List.map_map, Function.comp_def, Nat.testBit_succ]

theorem decBin_fixedBits_of_lt (w n : ℕ) (hn : n < 2^w) :
    decBin (AvoidPlast.fixedBits w n) = n := by
  induction w generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    subst n
    rfl
  | succ w ih =>
    rw [fixedBits_succ]
    change Nat.bit (n.testBit 0) (decBin (AvoidPlast.fixedBits w (n/2))) = n
    have hdiv : n/2 < 2^w := by rw [pow_succ] at hn; omega
    rw [ih _ hdiv]
    exact Nat.bit_testBit_zero_shiftRight_one n

theorem take_drop_ofFn_blocks {α : Type} {n : ℕ} (w : ℕ) (v : Fin n → List α)
    (hw : ∀ i, (v i).length = w) (i : Fin n) :
    (((List.ofFn v).flatten.drop (i.val*w)).take w) = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((v 0 ++ _).drop (0*w)).take w = v 0
      simp only [Nat.zero_mul, List.drop_zero]
      exact List.take_left' (hw 0)
    · change ((v 0 ++ _).drop ((j.val+1)*w)).take w = v j.succ
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (hw 0)]
      exact ih (fun k => v k.succ) (fun k => hw k.succ) j

@[simp] theorem decVec_encVec_checked (q k : ℕ) [NeZero q] (v : Fin k → ZMod q) :
    decVec q (Nat.clog 2 q) k (encVec q v) = v := by
  funext j
  unfold decVec encVec
  rw [take_drop_ofFn_blocks _ _ (by intro i; simp [AvoidPlast.fixedBits])]
  rw [decBin_fixedBits_of_lt _ _ ((ZMod.val_lt (v j)).trans_le (Nat.le_pow_clog (by decide) _))]
  exact ZMod.natCast_zmod_val _

private theorem encMat_as_encVec (q a b : ℕ) (A : Matrix (Fin a) (Fin b) (ZMod q)) :
    encMat q A =
      encVec q (fun t : Fin (a*b) => A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) := by
  unfold encMat encVec
  conv_rhs =>
    arg 1
    rw [List.ofFn_mul]
  rw [List.flatten_flatten]
  congr 1
  rw [List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  have hj : (⟨i.val * b + j.val, by
      calc
        i.val * b + j.val < (i.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ a*b := Nat.mul_le_mul_right _ i.isLt⟩ : Fin (a*b)) = finProdFinEquiv (i,j) := by
    apply Fin.ext
    change i.val * b + j.val = j.val + b * i.val
    ac_rfl
  simp [hj]

@[simp] theorem decMat_encMat_checked (q a b : ℕ) [NeZero q]
    (A : Matrix (Fin a) (Fin b) (ZMod q)) : decMat q a b (encMat q A) = A := by
  rw [encMat_as_encVec]
  unfold decMat
  rw [decVec_encVec_checked]
  ext i j
  change A (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = A i j
  simp

end PPSLattice

namespace PPSLattice

private theorem joint_map_apply_of_inj {α β : Type} (p : PMF α) (f : α → β)
    (h : Function.Injective f) (x : α) : (p.map f) (f x) = p x := by
  classical
  rw [PMF.map_apply,tsum_eq_single x]
  · simp
  · intro y hy
    exact if_neg (fun hxy => hy (h hxy).symm)

/-- The probability of an IID vector is the product of its coordinate masses. -/
theorem iidVec_apply_product {α : Type} (p : PMF α) (m : ℕ) (x : Fin m → α) :
    iidVec p m x = ∏ i, p (x i) := by
  classical
  induction m with
  | zero =>
    simp [iidVec, Subsingleton.elim x Fin.elim0]
  | succ m ih =>
    rw [iidVec, PMF.bind_apply, tsum_eq_single (x 0)]
    · have hinj : Function.Injective
          (Fin.cons (α := fun _ : Fin (m+1) => α) (x 0) : (Fin m → α) → (Fin (m+1) → α)) := by
        intro a b h
        simpa only [Fin.tail_cons] using congrArg Fin.tail h
      have hm : ((iidVec p m).map (Fin.cons (x 0))) x = iidVec p m (Fin.tail x) := by
        conv_lhs => rw [← Fin.cons_self_tail x]
        exact joint_map_apply_of_inj (iidVec p m) (Fin.cons (α := fun _ : Fin (m+1) => α) (x 0)) hinj (Fin.tail x)
      rw [hm, ih, Fin.prod_univ_succ]
      rfl
    · intro a ha
      suffices hh : ((iidVec p m).map (Fin.cons a)) x = 0 by rw [hh,mul_zero]
      apply (PMF.apply_eq_zero_iff _ _).mpr
      intro h
      obtain ⟨y,_,he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
      exact ha (by simpa using congrFun he 0)

private noncomputable def jointPMF {α β : Type} (p : PMF α) (r : PMF β) : PMF (α × β) :=
  p.bind fun a => r.map (a, ·)

theorem jointPMF_apply {α β : Type} (p : PMF α) (r : PMF β) (a : α) (b : β) :
    jointPMF p r (a,b) = p a*r b := by
  classical
  unfold jointPMF
  rw [PMF.bind_apply,tsum_eq_single a]
  · rw [joint_map_apply_of_inj r (a, ·) (fun x y h => congrArg Prod.snd h) b]
  · intro c hc
    suffices hN : (r.map (c, ·)) (a,b) = 0 by rw [hN,mul_zero]
    apply (PMF.apply_eq_zero_iff _ _).mpr
    intro h
    obtain ⟨d,_,hd⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    exact hc (congrArg Prod.fst hd)

end PPSLattice

namespace PPSLattice

/-- Splitting a vector of IID samples gives two independent blocks. -/
theorem iidVec_split_blocks {α : Type} (p : PMF α) (a b : ℕ) :
    (iidVec p (a+b)).map (vectorSplit a b) =
      (iidVec p a).bind (fun x => (iidVec p b).map (x, ·)) := by
  ext y
  obtain ⟨x,rfl⟩ := (vectorSplit (α:=α) a b).surjective y
  rw [joint_map_apply_of_inj _ _ (vectorSplit a b).injective]
  change iidVec p (a+b) x = jointPMF (iidVec p a) (iidVec p b) (vectorSplit a b x)
  rw [show (vectorSplit a b x) = ((vectorSplit a b x).1,(vectorSplit a b x).2) from rfl,
    jointPMF_apply, iidVec_apply_product, iidVec_apply_product, iidVec_apply_product,
    Fin.prod_univ_add]
  rfl

end PPSLattice

namespace PPSLattice

private theorem uniform_joint {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) = jointPMF (PMF.uniformOfFintype α) (PMF.uniformOfFintype β) := by
  ext ⟨a,b⟩
  rw [jointPMF_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv]
  all_goals simp

theorem uniformMat_split_blocks (q n a b : ℕ) [NeZero q] :
    (uniformMat q n (a+b)).map (matrixSplit n a b) =
      (uniformMat q n a).bind (fun A => (uniformMat q n b).map (A, ·)) := by
  rw [uniformMat_is_uniform, uniformMat_is_uniform, uniformMat_is_uniform,
    map_uniformOfFintype_equiv (matrixSplit n a b)]
  exact uniform_joint

/-- A fixed additive shift preserves the uniform public-matrix law. -/
theorem uniformMat_shift (q n m : ℕ) [NeZero q] (B : Matrix (Fin n) (Fin m) (ZMod q)) :
    (uniformMat q n m).map (fun A => A+B) = uniformMat q n m := by
  rw [uniformMat_is_uniform]
  exact map_uniformOfFintype_equiv (Equiv.addRight B)

end PPSLattice

namespace PPSLattice

private theorem pmf_bind_via_equiv {α β γ : Type} (p : PMF α) (e : α ≃ β) (k : α → PMF γ) :
    p.bind k = (p.map e).bind (k ∘ e.symm) := by
  rw [PMF.bind_map]
  congr 1
  funext a
  simp

private theorem pmf_map_via_equiv {α β γ : Type} (p : PMF α) (e : α ≃ β) (f : α → γ) :
    p.map f = (p.map e).map (f ∘ e.symm) := by
  rw [PMF.map_comp]
  congr 1
  funext a
  simp

end PPSLattice

namespace PPSLattice

private theorem lweSplit_syndrome {q n a b : ℕ}
    (A : Matrix (Fin n) (Fin a) (ZMod q)) (B : Matrix (Fin n) (Fin b) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin a → ZMod q) (f : Fin b → ZMod q) :
    lweSplit q n a b ((matrixSplit n a b).symm (A,B),
      lweSyndrome ((matrixSplit n a b).symm (A,B)) s ((vectorSplit a b).symm (e,f))) =
      (A,B,lweSyndrome A s e,lweSyndrome B s f) := by
  simp only [lweSplit,Equiv.apply_symm_apply]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · funext j
    simp [vectorSplit,matrixSplit,lweSyndrome,Fin.append_left]
  · funext j
    simp [vectorSplit,matrixSplit,lweSyndrome,Fin.append_right]

private theorem lweSplit_uniform {q n a b : ℕ}
    (A : Matrix (Fin n) (Fin a) (ZMod q)) (B : Matrix (Fin n) (Fin b) (ZMod q))
    (e : Fin a → ZMod q) (f : Fin b → ZMod q) :
    lweSplit q n a b ((matrixSplit n a b).symm (A,B),(vectorSplit a b).symm (e,f)) =
      (A,B,e,f) := by simp [lweSplit]

end PPSLattice

namespace PPSLattice

theorem lweSample_split_blocks (q n a b : ℕ) [NeZero q] (χ : ℝ) (real : Bool) :
    (lweSample q n (a+b) χ real).map (lweSplit q n a b) = lweBlocksLaw q n a b χ real := by
  unfold lweSample lweBlocksLaw
  rw [PMF.map_bind, pmf_bind_via_equiv (uniformMat q n (a+b)) (matrixSplit n a b),
    uniformMat_split_blocks, PMF.bind_bind]
  congr 1
  funext A
  rw [PMF.bind_map]
  congr 1
  funext B
  simp only [Function.comp_apply, PMF.map_comp]
  cases real with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    rw [pmf_map_via_equiv (iidVec (uniformZq q) (a+b)) (vectorSplit a b), iidVec_split_blocks,
      PMF.map_bind]
    congr 1
    funext e
    rw [PMF.map_comp]
    congr 1
    funext f
    exact lweSplit_uniform A B e f
  | true =>
    simp only [if_true, PMF.map_bind, PMF.map_comp]
    congr 1
    funext s
    rw [pmf_map_via_equiv (iidVec (dGaussZq q χ) (a+b)) (vectorSplit a b), iidVec_split_blocks,
      PMF.map_bind]
    congr 1
    funext e
    rw [PMF.map_comp]
    congr 1
    funext f
    exact lweSplit_syndrome A B s e f

end PPSLattice

namespace PPSLattice

private theorem pmf_rotate_four {α β γ δ ω : Type} (p : PMF α) (q : PMF β) (r : PMF γ) (s : PMF δ)
    (k : α → β → γ → δ → PMF ω) :
    (p.bind fun a => q.bind fun b => r.bind fun c => s.bind fun d => k a b c d) =
      s.bind fun d => p.bind fun a => q.bind fun b => r.bind fun c => k a b c d := by
  calc
    _ = p.bind (fun a => q.bind fun b => s.bind fun d => r.bind fun c => k a b c d) := by
      apply congrArg (PMF.bind p)
      funext a
      apply congrArg (PMF.bind q)
      funext b
      rw [PMF.bind_comm r s]
    _ = p.bind (fun a => s.bind fun d => q.bind fun b => r.bind fun c => k a b c d) := by
      apply congrArg (PMF.bind p)
      funext a
      rw [PMF.bind_comm q s]
    _ = _ := PMF.bind_comm p s _

private theorem listOfFn_lweSyndrome {q n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    List.ofFn (lweSyndrome M s e) = List.ofFn (fun j => (∑ i,s i*M i j)+e j) := rfl

theorem ppsFigureHybridRaw_projection (P : Params) (H : HomEval) (payload : Bool)
    (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ) :
    ppsFigureHybridRaw P H payload true lam N istar crs muA S =
      (hybrid56RealLatent P payload lam N istar crs).bind
        (fun x => ppsLWEProjectionRaw P H payload lam N istar crs muA x S) := by
  unfold ppsFigureHybridRaw ppsFigureHybridRawWithNoise hybrid56RealLatent ppsLWEProjectionRaw
  simp only [Bool.and_true, if_true, PMF.bind_bind, PMF.bind_map]
  let muLaw := hybrid56Mu payload lam muA
  let sLaw := iidVec (uniformZq (P.q lam N)) (P.n lam N)
  let eLaw := iidVec (dGaussZq (P.q lam N) (P.chi lam N)) (Nat.clog 2 N*P.m lam N)
  let PLaw := uniformMat (P.q lam N) (P.n lam N) lam
  change muLaw.bind (fun mu => sLaw.bind fun s => eLaw.bind fun e => PLaw.bind fun Pm => _) = _
  rw [PMF.bind_comm muLaw sLaw]
  apply congrArg (PMF.bind sLaw)
  funext s
  rw [PMF.bind_comm muLaw eLaw]
  apply congrArg (PMF.bind eLaw)
  funext e
  rw [PMF.bind_comm muLaw PLaw]
  apply congrArg (PMF.bind PLaw)
  funext Pm
  let M := decMat (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N) crs -
    kronG (P.q lam N) (P.n lam N) (P.m lam N) (Nat.clog 2 N) (encvec N istar)
  let finish (mu : Str) (tg et ep : Fin lam → ZMod (P.q lam N)) :=
    (hybrid56PackCoins P lam N).map
      (fun r => affineRaw56 P H lam N istar crs S
        (Pm,lweSyndrome M s e,if payload then lweSyndrome Pm s ep else fun _ => 0) mu tg et r)
  have hPerm := pmf_rotate_four muLaw (hybrid56Tag P lam N) (hybrid56Smudge P lam N)
    (if payload then iidVec (dGaussZq (P.q lam N) (P.chi lam N)) lam
     else PMF.pure (fun _ => 0)) finish
  cases payload <;>
    simpa [finish,affineRaw56,listOfFn_lweSyndrome,lweSyndrome,M,muLaw,Function.comp_def,hybrid56Mu,hybrid56Tag,hybrid56Smudge,hybrid56PackCoins]
      using hPerm

theorem ppsUniformVectorOutput_projection (P : Params) (H : HomEval) (payload : Bool)
    (lam N istar : ℕ) (crs muA : Str) (S : Finset ℕ) :
    ppsUniformVectorOutput P H payload lam N istar crs muA (hybrid56Tag P lam N) S =
      (hybrid56UniformLatent P payload lam N).bind
        (fun x => ppsLWEProjectionRaw P H payload lam N istar crs muA x S) := by
  unfold ppsUniformVectorOutput hybrid56UniformLatent ppsLWEProjectionRaw
  simp only [PMF.bind_bind,PMF.bind_map]
  let cLaw := iidVec (uniformZq (P.q lam N)) (Nat.clog 2 N*P.m lam N)
  let PLaw := uniformMat (P.q lam N) (P.n lam N) lam
  apply congrArg (PMF.bind cLaw)
  funext c
  apply congrArg (PMF.bind PLaw)
  funext Pm
  let uLaw := if payload then iidVec (uniformZq (P.q lam N)) lam else PMF.pure (fun _ => 0)
  let etLaw := hybrid56Smudge P lam N
  let muLaw := hybrid56Mu payload lam muA
  let tagLaw := hybrid56Tag P lam N
  change etLaw.bind (fun et => uLaw.bind fun u => muLaw.bind fun mu => tagLaw.bind fun tg => _) =
    uLaw.bind (fun u => muLaw.bind fun mu => tagLaw.bind fun tg => etLaw.bind fun et => _)
  rw [PMF.bind_comm etLaw uLaw]
  apply congrArg (PMF.bind uLaw)
  funext u
  rw [PMF.bind_comm etLaw muLaw]
  apply congrArg (PMF.bind muLaw)
  funext mu
  rw [PMF.bind_comm etLaw tagLaw]
  apply congrArg (PMF.bind tagLaw)
  funext tg
  congr 1
  funext et
  apply congrArg (PMF.map · _)
  funext r
  unfold affineRaw56
  simp [sub_eq_add_neg,add_comm,add_left_comm]

end PPSLattice

namespace PPSLattice

/-- One LWE challenge supplies the CRS and precisely the latent mode- or
payload-hybrid data. The real case uses one secret in both syndrome blocks. -/
theorem hybrid56_lwe_latent (P : Params) (payload : Bool) (lam N istar : ℕ)
    [NeZero (P.q lam N)] (real : Bool) :
    ((lweSample (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N+lam) (P.chi lam N) real).map
      (liftHybrid56Challenge P payload lam N istar ∘ lweSplit _ _ _ _)) =
      (((uniformMat (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N)).map (encMat (P.q lam N))).bind
        fun crs => (if real then hybrid56RealLatent P payload lam N istar crs
                    else hybrid56UniformLatent P payload lam N).map (crs, ·)) := by
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let a := Nat.clog 2 N * m
  let D := kronG q n m (Nat.clog 2 N) (encvec N istar)
  let Mlaw := uniformMat q n a
  let U : Matrix (Fin n) (Fin a) (ZMod q) → Str := fun M => encMat q (M+D)
  rw [← PMF.map_comp, lweSample_split_blocks, PMF.bind_map]
  have hshift := uniformMat_shift q n a D
  change (lweBlocksLaw q n a lam (P.chi lam N) real).map _ =
    Mlaw.bind (fun A => (if real then hybrid56RealLatent P payload lam N istar (encMat q A)
                    else hybrid56UniformLatent P payload lam N).map (encMat q A, ·))
  rw [show Mlaw = Mlaw.map (fun M => M+D) from hshift.symm, PMF.bind_map]
  -- Use the unshifted matrix as the outer draw before building the CRS.
  conv_lhs => unfold lweBlocksLaw
  rw [PMF.map_bind]
  apply congrArg (PMF.bind Mlaw)
  funext M
  change _ = (if real then hybrid56RealLatent P payload lam N istar (U M)
                    else hybrid56UniformLatent P payload lam N).map (U M, ·)
  cases real with
  | false =>
    simp only [Bool.false_eq_true, if_false, PMF.map_bind, PMF.map_comp]
    unfold hybrid56UniformLatent
    simp only [PMF.map_bind, PMF.map_comp]
    let plaw := uniformMat q n lam
    let cl := iidVec (uniformZq q) a
    change plaw.bind (fun Pm => cl.bind fun c => _) = cl.bind (fun c => plaw.bind fun Pm => _)
    rw [PMF.bind_comm plaw cl]
    apply congrArg (PMF.bind cl)
    funext c
    apply congrArg (PMF.bind plaw)
    funext Pm
    cases payload with
    | false =>
      simp only [Bool.false_eq_true, if_false, PMF.pure_map, Function.comp_apply]
      change (iidVec (uniformZq q) lam).map (Function.const _ (U M,Pm,c,fun _ => 0)) = _
      rw [PMF.map_const]
    | true => rfl
  | true =>
    unfold hybrid56RealLatent
    simp only [if_true, PMF.map_bind, PMF.map_comp]
    have hDecode : decMat q n a (U M) - D = M := by
      dsimp [U]
      rw [decMat_encMat_checked,add_sub_cancel_right]
    let plaw := uniformMat q n lam
    let slaw := iidVec (uniformZq q) n
    let elaw := iidVec (dGaussZq q (P.chi lam N)) a
    change plaw.bind (fun Pm => slaw.bind fun s => elaw.bind fun e => _) =
      slaw.bind (fun s => elaw.bind fun e => plaw.bind fun Pm => _)
    rw [PMF.bind_comm plaw slaw]
    apply congrArg (PMF.bind slaw)
    funext s
    rw [PMF.bind_comm plaw elaw]
    apply congrArg (PMF.bind elaw)
    funext e
    apply congrArg (PMF.bind plaw)
    funext Pm
    cases payload with
    | false =>
      simp only [Bool.false_eq_true, if_false, PMF.pure_map, Function.comp_apply]
      rw [show decMat q n a (U M)-D = M from hDecode]
      change (iidVec (dGaussZq q (P.chi lam N)) lam).map
        (Function.const _ (U M,Pm,lweSyndrome M s e,fun _ => 0)) = _
      rw [PMF.map_const]
    | true =>
      rw [show decMat q n a (U M)-D = M from hDecode]
      rfl

end PPSLattice

namespace PPSLattice

/-- Randomness used only by the unique challenge-key query can be drawn
before the adaptive run. Ordinary encryption queries and abort rules are
preserved exactly. -/
theorem runMiddleHybrid_hoist {Ω : Type} (latent : PMF Ω) (E : PPS) (A : RestrictedDec.Adversary)
    (lam N : ℕ) (crs msk : Str) (istar : ℕ) (payload : Bool) (nonce : Str)
    (keyLaw : Ω → Finset ℕ → PMF Str) (fuel : ℕ) (state input : Str) :
    runMiddleHybrid E A lam N crs msk istar payload nonce
      (fun S => latent.bind (fun w => keyLaw w S)) fuel state input =
      latent.bind (fun w => runMiddleHybrid E A lam N crs msk istar payload nonce
        (keyLaw w) fuel state input) := by
  induction fuel generalizing state input with
  | zero => simp [runMiddleHybrid,ppsRunAbortQuery,PMF.bind_const]
  | succ fuel ih =>
    simp only [runMiddleHybrid,ppsRunAbortQuery]
    rw [PMF.bind_comm latent (A.activate lam state input)]
    apply congrArg (PMF.bind (A.activate lam state input))
    funext reply
    cases decPMove reply.2 with
    | guess guess => simp [PMF.bind_const]
    | query i mu =>
      by_cases hQuery : i ∈ Finset.Icc 1 N ∧ i ≠ istar ∧ mu.length = lam
      · simp only [if_pos hQuery]
        rw [PMF.bind_comm latent (E.skEnc lam N crs msk i mu)]
        apply congrArg (PMF.bind (E.skEnc lam N crs msk i mu))
        funext ct
        by_cases hit : decide (ciphertextNonce ct = nonce) = true
        · simp [hit, PMF.bind_const]
        · simp only [if_neg hit]
          exact ih reply.1 ct
      · simp only [if_neg hQuery]
        exact ih reply.1 []
    | setS S =>
      by_cases hSet : S ⊆ Finset.Icc 1 N ∧ ((payload = true ∧ istar ∉ S) ∨ (payload = false ∧ istar ∈ S))
      · simp only [if_pos hSet]
        rw [PMF.bind_bind]
      · simp [hSet,PMF.bind_const]

end PPSLattice

namespace PPSLattice

private theorem hybrid56AfterCRS_hoist {Ω : Type} (latent : PMF Ω)
    (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam N istar : ℕ)
    (state nonce crs : Str) (rawLaw : Ω → Finset ℕ → PMF Str) :
    hybrid56AfterCRS P K sC H F G payload A lam N istar state nonce crs
      (fun S => latent.bind (fun x => rawLaw x S)) =
      latent.bind (fun x => hybrid56AfterCRS P K sC H F G payload A lam N istar state nonce crs (rawLaw x)) := by
  unfold hybrid56AfterCRS
  let GLaw := G.setup lam (sC lam N (P.n lam N) (P.q lam N)) (c46InLen P lam N)
  let FLaw := F.sim1 lam (c46L P sC G lam N) nonce
  let M := AvgPHETH.uniformDist (c46L P sC G lam N)
  rw [PMF.bind_comm latent GLaw]
  apply congrArg (PMF.bind GLaw)
  funext gk
  rw [PMF.bind_comm latent FLaw]
  apply congrArg (PMF.bind FLaw)
  funext eqKey
  rw [PMF.bind_comm latent M]
  apply congrArg (PMF.bind M)
  funext challenge
  let q := P.q lam N
  let n := P.n lam N
  let m := P.m lam N
  let mat := decMat q n (Nat.clog 2 N * m) crs
  let inp := fun S => encMat q (H.evalF q n m (Nat.clog 2 N) mat (memCircuit N S))
  let keyFull := middleKeyLaw G F eqKey gk challenge inp (G.inpGarb gk ∘ inp)
    (fun S => latent.bind (fun x => rawLaw x S))
  let keyShared := fun x => middleKeyLaw G F eqKey gk challenge inp (G.inpGarb gk ∘ inp) (rawLaw x)
  have hKey : keyFull = fun S => latent.bind (fun x => keyShared x S) := by
    funext S
    simp only [keyFull,keyShared,middleKeyLaw,PMF.bind_bind]
  let E := construction46 P K sC H F G
  let msk := BeyondDS.tup [eqKey,gk]
  let first := BeyondDS.tup [crs,BeyondDS.tup [nonce,challenge]]
  change runMiddleHybrid E A lam N crs msk istar payload nonce
    keyFull (A.p.eval lam) state first = _
  rw [hKey]
  exact runMiddleHybrid_hoist latent E A lam N crs msk istar payload nonce
    keyShared (A.p.eval lam) state first

end PPSLattice

namespace PPSLattice

/-- The exact ideal reduction yields Hybrid 5 in the real LWE world and
Hybrid 6 in the uniform world, in either PPS security experiment. -/
theorem ppsHybrid56LWE_eq (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (real : Bool)
    (hQ : ∀ N ≥ 1, 0 < P.q lam N) :
    ppsHybrid56LWE P K sC H F G payload A lam real =
      (if real then ppsHybrid45 P K sC H F G payload true A lam
       else ppsHybridUniformVector P K sC H F G payload A lam
          (fun N => iidVec (tgLaw (P.q lam N) (P.B lam N)) lam)) := by
  let rawLaw (N i : ℕ) (crs mu : Str) (S : Finset ℕ) : PMF Str :=
    if real then ppsFigureHybridRaw P H payload true lam N i crs mu S else
      ppsUniformVectorOutput P H payload lam N i crs mu (iidVec (tgLaw (P.q lam N) (P.B lam N)) lam) S
  have hRight : (if real then ppsHybrid45 P K sC H F G payload true A lam
       else ppsHybridUniformVector P K sC H F G payload A lam
          (fun N => iidVec (tgLaw (P.q lam N) (P.B lam N)) lam)) =
      ppsMiddleHybrid P K sC H F G payload A lam rawLaw := by cases real <;> rfl
  rw [hRight]
  unfold ppsHybrid56LWE ppsMiddleHybrid
  apply congrArg (PMF.bind (A.activate lam [] (BeyondDS.tup [])))
  funext r0
  let fs := BeyondDS.untup r0.2
  let N := decBin (fs.getD 0 [])
  let i := decBin (fs.getD 1 [])
  let muA := fs.getD 2 []
  by_cases hv : i ∈ Finset.Icc 1 N ∧ (payload = true → muA.length = lam)
  · have hN : 1 ≤ N := (Finset.mem_Icc.mp hv.1).1.trans (Finset.mem_Icc.mp hv.1).2
    letI : NeZero (P.q lam N) := ⟨(hQ N hN).ne'⟩
    dsimp only
    have hv' : decBin ((BeyondDS.untup r0.2).getD 1 []) ∈
        Finset.Icc 1 (decBin ((BeyondDS.untup r0.2).getD 0 [])) ∧
        (payload = true → ((BeyondDS.untup r0.2).getD 2 []).length = lam) := hv
    simp only [if_pos hv']
    apply congrArg (PMF.bind (AvgPHETH.uniformDist lam))
    funext nonce
    let uw := uniformMat (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N)
    let f := liftHybrid56Challenge P payload lam N i ∘
      lweSplit (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N) lam
    let rest (z : Str × HalfProjection P lam N) :=
      hybrid56AfterCRS P K sC H F G payload A lam N i r0.1 nonce z.1
        (ppsLWEProjectionRaw P H payload lam N i z.1 muA z.2)
    have hLat :=
      hybrid56_lwe_latent P payload lam N i real
    change (lweSample (P.q lam N) (P.n lam N) (Nat.clog 2 N*P.m lam N+lam)
       (P.chi lam N) real).bind (rest ∘ f) =
       (uw.map (encMat (P.q lam N))).bind (fun crs =>
         hybrid56AfterCRS P K sC H F G payload A lam N i r0.1 nonce crs (rawLaw N i crs muA))
    rw [← PMF.bind_map, hLat, PMF.bind_bind]
    apply congrArg (PMF.bind (uw.map (encMat (P.q lam N))))
    funext crs
    rw [PMF.bind_map]
    have hRaw : rawLaw N i crs muA = fun S =>
        (if real then hybrid56RealLatent P payload lam N i crs
          else hybrid56UniformLatent P payload lam N).bind (fun z =>
            ppsLWEProjectionRaw P H payload lam N i crs muA z S) := by
      funext S
      cases real
      · exact ppsUniformVectorOutput_projection P H payload lam N i crs muA S
      · exact ppsFigureHybridRaw_projection P H payload lam N i crs muA S
    rw [hRaw]
    exact (hybrid56AfterCRS_hoist _ P K sC H F G payload A lam N i r0.1 nonce crs
      (fun z S => ppsLWEProjectionRaw P H payload lam N i crs muA z S)).symm
  · dsimp only
    have hv' : ¬ (decBin ((BeyondDS.untup r0.2).getD 1 []) ∈
        Finset.Icc 1 (decBin ((BeyondDS.untup r0.2).getD 0 [])) ∧
        (payload = true → ((BeyondDS.untup r0.2).getD 2 []).length = lam)) := hv
    simp only [if_neg hv']

end PPSLattice

theorem solution (P : PPSLattice.Params)
    (K : QAlgorithms.Complexity.Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : PPSLattice.HomEval) (F : PPSLattice.SEPRF) (G : PPSLattice.Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (real : Bool)
    (hQ : ∀ N ≥ 1, 0 < P.q lam N) :
    PPSLattice.ppsHybrid56LWE P K sC H F G payload A lam real =
      (if real then PPSLattice.ppsHybrid45 P K sC H F G payload true A lam
       else PPSLattice.ppsHybridUniformVector P K sC H F G payload A lam
          (fun N => PPSLattice.iidVec (PPSLattice.tgLaw (P.q lam N) (P.B lam N)) lam)) :=
  PPSLattice.ppsHybrid56LWE_eq P K sC H F G payload A lam real hQ
