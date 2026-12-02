-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_singleTrial_uniform
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T16:51:02.825075+00:00
-- url     : https://prove2.me/submissions/75f1733c-2367-4659-a007-7b9b2a38614c

import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_4a.hex_58.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame_right
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Definitions.hex_88.hex_54.Def_GL2QFT_Circuits_CoherentFourierReadout

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3600
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open GL2QFT.Circuits.ShorSampling ShorCleanSemanticsRL ShorCleanCodesRL


open scoped Matrix Kronecker
namespace ShorOneTrial

-- Fourier orthogonality and the Gram-to-norm argument are adapted from the
-- mission's accepted cyclic QFT proof, b47e5973-0166-4924-8e3f-8bd869a34a12.
variable {n : ℕ} [NeZero n]

lemma chi (x y : ZMod n) :
    qftModMat n y x = FieldData.isqrt n * ZMod.stdAddChar (x*y) := by
  have h := ZMod.toCircle_natCast (N := n) (x.val*y.val)
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h
  simpa only [qftModMat, Matrix.of_apply, Nat.cast_mul, ZMod.stdAddChar_apply, h]

lemma chi_star (t : ZMod n) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change star ((ZMod.toCircle t : Circle) : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma scale (n : ℕ) [NeZero n] :
    (FieldData.isqrt n * FieldData.isqrt n) * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := Real.sq_sqrt hn.le
  have hsp := Real.sqrt_pos.2 hn
  simp only [FieldData.isqrt]
  norm_cast
  field_simp
  nlinarith

lemma scale_star (n : ℕ) : star (FieldData.isqrt n) = FieldData.isqrt n := by
  simp [FieldData.isqrt, RCLike.star_def]

lemma orthogonal (a x : ZMod n) :
    ∑ z, star (qftModMat n z a) * qftModMat n z x = if a = x then 1 else 0 := by
  have hs (t : ZMod n) : ∑ z, ZMod.stdAddChar (t*z) = if t=0 then (n:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
  have term (z : ZMod n) : star (qftModMat n z a) * qftModMat n z x =
      (FieldData.isqrt n * FieldData.isqrt n) * ZMod.stdAddChar ((x-a)*z) := by
    rw [chi, chi, star_mul, chi_star, scale_star, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, hs]
  by_cases h : a=x
  · subst x; simpa using scale n
  · simp [sub_ne_zero.mpr (Ne.symm h), h]

lemma code_injective {n w : ℕ} [NeZero n] (hn : n ≤ 2^w) :
    Function.Injective (zmodCode w n) := by
  intro x y h
  apply ZMod.val_injective
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k<w
  · exact congrFun h ⟨k,hk⟩
  · have hb : 2^w ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow ((ZMod.val_lt x).trans_le (hn.trans hb)),
      Nat.testBit_lt_two_pow ((ZMod.val_lt y).trans_le (hn.trans hb))]

private theorem norm_action_of_iso {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix Y X ℂ) (h : M.conjTranspose * M = 1) (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 (M.mulVec ψ.ofLp)‖ ≤ ‖ψ‖ := by
  let T := M.toEuclideanLin
  have ht : T.adjoint (T ψ) = ψ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change WithLp.toLp 2 (M.conjTranspose.mulVec (M.mulVec ψ.ofLp)) = ψ
    rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hi := LinearMap.adjoint_inner_left T ψ (T ψ)
  rw [ht, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
  have hn : ‖ψ‖ ^ 2 = ‖T ψ‖ ^ 2 := by exact_mod_cast hi
  change ‖T ψ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg (T ψ)]


private lemma fourier_iso (n : ℕ) [NeZero n] : (qftModMat n)ᴴ * qftModMat n = 1 := by
  ext i j
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply] using orthogonal i j

private lemma left_frame {A X Y : Type} [DecidableEq A] (T : Matrix Y X ℂ) :
    frameMat (A := A) T = (1 : Matrix A A ℂ) ⊗ₖ T := by
  ext ⟨a,y⟩ ⟨b,x⟩
  by_cases h : a = b <;> simp [frameMat,Matrix.one_apply,Matrix.kronecker_apply,h]

private lemma right_frame {B X Y : Type} [DecidableEq B] (T : Matrix Y X ℂ) :
    frameMatRight (B := B) T = T ⊗ₖ (1 : Matrix B B ℂ) := by
  ext ⟨y,a⟩ ⟨x,b⟩
  by_cases h : a = b <;> simp [frameMatRight,Matrix.one_apply,Matrix.kronecker_apply,h]

private lemma tensor_iso {X Y S T : Type} [Fintype Y] [Fintype T] [DecidableEq X] [DecidableEq S]
    (a : Matrix Y X ℂ) (b : Matrix T S ℂ) (ha : aᴴ*a=1) (hb : bᴴ*b=1) :
    (a ⊗ₖ b)ᴴ * (a ⊗ₖ b) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ha,hb,Matrix.one_kronecker_one]

private lemma comp_iso {X Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
    (a : Matrix Y X ℂ) (b : Matrix Z Y ℂ) (ha : aᴴ*a=1) (hb : bᴴ*b=1) :
    (b*a)ᴴ*(b*a)=1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc bᴴ, hb, Matrix.one_mul,ha]

private lemma col_iso {X Y Z : Type} [Fintype Z] [DecidableEq X] [DecidableEq Y]
    (a : Matrix Z Y ℂ) (i : X → Y) (hi : Function.Injective i) (ha : aᴴ*a=1) :
    (a.submatrix id i)ᴴ * (a.submatrix id i) = 1 := by
  ext x y
  have he := congrFun (congrFun ha (i x)) (i y)
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply, Matrix.submatrix_apply,
    id_eq,hi.eq_iff] using he

private lemma perm_iso {X Y : Type} [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) : (permMat f)ᴴ * permMat f = 1 := by
  ext x y
  rw [Matrix.mul_apply,Finset.sum_eq_single (f x)]
  · by_cases h : x = y <;> simp [permMat,Matrix.one_apply,h,hf.eq_iff]
  · intro j _ hj
    simp [permMat,Matrix.conjTranspose_apply,hj]
  · simp

private def paired (n : ℕ) := (qftModMat n) ⊗ₖ (qftModMat n)

private lemma pair_zero (y : ZMod n × ZMod n) : paired n y (0,0) = FieldData.isqrt n ^ 2 := by
  simp [paired,Matrix.kronecker_apply,qftModMat,pow_two]

private def initial {X : Type} (n : ℕ) (x : X) : X × (ZMod n × ZMod n) := (x,0,0)

private def prep {X : Type} [DecidableEq X] (n : ℕ) :
    Matrix (X × (ZMod n × ZMod n)) X ℂ :=
  (frameMat (paired n)).submatrix id (initial n)

private lemma prep_entry {X : Type} [DecidableEq X] (x y : X) (p : ZMod n × ZMod n) :
    prep n (y,p) x = if y=x then FieldData.isqrt n ^ 2 else 0 := by
  simp [prep,frameMat,initial,pair_zero]

private def tag {X : Type} (d : X → ZMod n) (p : X × (ZMod n × ZMod n)) :
    (X × (ZMod n × ZMod n)) × ZMod n := (p, p.2.1+d p.1*p.2.2)

private lemma tag_inj {X : Type} (d : X → ZMod n) : Function.Injective (tag d) :=
  fun _ _ h => congrArg Prod.fst h

private lemma tag_entry {X : Type} [Fintype X] [DecidableEq X]
    (d : X → ZMod n) (x y : X) (a b t : ZMod n) :
    (permMat (tag d) * prep (X := X) n) ((y,a,b),t) x =
      if t=a+d y*b then (if y=x then FieldData.isqrt n ^ 2 else 0) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y,a,b)]
  · by_cases h : t=a+d y*b <;> simp [tag,permMat,h,prep_entry]
  · intro j _ hj
    have hne : ((y,a,b),t) ≠ tag d j := fun h => hj (congrArg Prod.fst h).symm
    simp [permMat,hne]
  · simp

private lemma post_apply {X : Type} [Fintype X] [DecidableEq X]
    (B : Matrix ((X × (ZMod n × ZMod n)) × ZMod n) X ℂ)
    (x y : X) (uv : ZMod n × ZMod n) (t : ZMod n) :
    (frameMatRight (B := ZMod n) (frameMat (A := X) (paired n)) * B) ((y,uv),t) x =
      ∑ a, ∑ b, paired n uv (a,b) * B ((y,a,b),t) x := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,frameMatRight,frameMat,Matrix.of_apply]
  rw [Finset.sum_eq_single y]
  · simp [ite_mul, Finset.sum_ite_eq]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private lemma trial_eq {X : Type} [Fintype X] [DecidableEq X] (d : X → ZMod n) :
    frameMatRight (B := ZMod n) (frameMat (A := X) (paired n)) * (permMat (tag d) * prep (X := X) n) =
      trialMat (fun x => trialAmp (d x)) := by
  ext ⟨⟨y,u,v⟩,t⟩ x
  rw [post_apply]
  simp only [tag_entry,trialMat,Matrix.of_apply]
  split_ifs with h
  · subst y
    rw [Finset.sum_comm]
    unfold trialAmp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single (t - d x*b)]
    · simp [paired,Matrix.kronecker_apply,mul_comm]
    · intro a _ ha
      have hb : t ≠ a + d x * b := fun he => ha (eq_sub_of_add_eq he.symm)
      simp [hb]
    · simp
  · simp [h]

open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic in
private lemma width_add {P : FieldData → Prop} {A B : FieldData → ℕ}
    (hA : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (A D))
    (hB : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (B D)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (A D+B D) := by
  obtain ⟨f,hf,ha⟩ := hA
  obtain ⟨g,hg,hb⟩ := hB
  let join := fun x : Str => (f x).reverse.tail.reverse ++ g x
  have hr : Poly (List.reverse : Str → Str) := QMCNumericRuntime.parser_reverse_poly
  have hleft := Poly.comp hr (Poly.comp Poly.list_tail (Poly.comp hr (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hf)))
  have ⟨p⟩ : Poly join := Poly.comp (f := fun p : Str × Str => p.1 ++ p.2)
    Poly.list_append (Poly.pair hleft (PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable hg))
  refine ⟨join,⟨((BooleanLists.packProgram.comp p).comp BooleanLists.unpackProgram).stock⟩,?_⟩
  intro D hD
  simp only [join,ha D hD,hb D hD,encNat,List.replicate_add,List.append_assoc,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.reverse_replicate,
    List.cons_append,List.tail_cons]

end ShorOneTrial
open ShorOneTrial

theorem solution
    {P : FieldData → Prop}
    {X : FieldData → Type} [∀ D, Fintype (X D)] [∀ D, DecidableEq (X D)]
    {mX : FieldData → ℕ} (cx : ∀ D, X D → Qubits (mX D))
    (N W : FieldData → ℕ) [∀ D, NeZero (N D)]
    (dlogMap : ∀ D, X D → ZMod (N D))
    (mulInv : ∀ D, ZMod (N D) → X D)
    (hInj : ∀ D, P D → Function.Injective (mulInv D))
    (hcx_inj : ∀ D, P D → Function.Injective (cx D))
    (hN : ∀ D, P D → 1 ≤ N D ∧ N D < 2 ^ W D)
    (hfN : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = LocalHamiltonian.encBin (N D))
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)

    (hqft : UniformlyImplementsOn P (fun D => zmodCode (W D) (N D))
      (fun D => zmodCode (W D) (N D)) (fun D => qftModMat (N D)))
    (hpow : UniformlyImplementsOn P
      (fun D => appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D))))
      (fun D => appendCode (appendCode (cx D) (appendCode (zmodCode (W D) (N D)) (zmodCode (W D) (N D)))) (cx D))
      (fun D => permMat fun p : X D × (ZMod (N D) × ZMod (N D)) =>
        (p, mulInv D (p.2.1 + dlogMap D p.1 * p.2.2)))) :
    UniformlyImplementsOn P (fun D => trialIn (cx D) (W D) (N D))
      (fun D => trialOut (cx D) (W D) (N D) (fun t => cx D (mulInv D t)))
      (fun D => trialMat (fun x => trialAmp (dlogMap D x))) := by
  classical
  let z := fun D => zmodCode (W D) (N D)
  let pairCode := fun D => appendCode (z D) (z D)
  let mainCode := fun D => appendCode (cx D) (pairCode D)
  let label := fun D t => cx D (mulInv D t)
  have hz : ∀ D, P D → Function.Injective (z D) := fun D hD => code_injective (hN D hD).2.le
  have hlab : ∀ D, P D → Function.Injective (label D) := fun D hD => (hcx_inj D hD).comp (hInj D hD)
  have first := uniformlyImplementsOn_frame_right z hqft hz hfW hfW
  have second := uniformlyImplementsOn_frame z hqft hz hfW
  have hPair : UniformlyImplementsOn P pairCode pairCode (fun D => paired (N D)) := by
    refine uniformlyImplementsOn_eq (uniformlyImplementsOn_seq first second ?_) ?_
    · intro D _
      apply norm_action_of_iso
      rw [right_frame]
      exact tensor_iso _ _ (fourier_iso _) (by simp)
    · intro D _
      rw [left_frame,right_frame,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
      rfl
  have hfr := uniformlyImplementsOn_frame cx hPair hcx_inj hfmX
  have hprep : UniformlyImplementsOn P (fun D => trialIn (cx D) (W D) (N D)) mainCode
      (fun D => prep (X := X D) (N D)) :=
    uniformlyImplementsOn_restrict (fun D => initial (X := X D) (N D)) (fun _ => id) hfr
      (fun _ _ _ _ h => congrArg Prod.fst h) (fun _ _ => Function.injective_id)
      (by intro _ _ _ y h; exact (h y rfl).elim)
  let relabel := fun D (p : (X D × (ZMod (N D) × ZMod (N D))) × ZMod (N D)) => (p.1,mulInv D p.2)
  have htag : UniformlyImplementsOn P mainCode
      (fun D => trialOut (cx D) (W D) (N D) (label D)) (fun D => permMat (tag (dlogMap D))) := by
    have restricted := uniformlyImplementsOn_restrict
      (fun D (p : X D × (ZMod (N D) × ZMod (N D))) => p) relabel hpow
      (fun _ _ => Function.injective_id) (by
        intro D hD ⟨p,t⟩ ⟨p',t'⟩ h
        change (p,mulInv D t) = (p',mulInv D t') at h
        obtain ⟨hp,ht⟩ := Prod.mk.inj h
        exact Prod.ext hp (hInj D hD ht)) (by
        intro D _ x y h
        have hne : y ≠ (x,mulInv D (x.2.1+dlogMap D x.1*x.2.2)) :=
          fun he => h (tag (dlogMap D) x) he.symm
        simp [permMat,hne])
    refine uniformlyImplementsOn_eq restricted ?_
    intro D hD
    ext ⟨p,t⟩ x
    simp [permMat,relabel,tag,Prod.ext_iff,(hInj D hD).eq_iff]
  have preIso (D : FieldData) : (prep (X := X D) (N D))ᴴ * prep (X := X D) (N D) = 1 := by
    apply col_iso (frameMat (A := X D) (paired (N D))) (initial (X := X D) (N D)) (fun _ _ h => congrArg Prod.fst h)
    rw [left_frame]
    exact tensor_iso _ _ (by simp) (tensor_iso _ _ (fourier_iso _) (fourier_iso _))
  have before := uniformlyImplementsOn_seq hprep htag (fun D _ => norm_action_of_iso _ (preIso D))
  have post := uniformlyImplementsOn_frame_right label hfr hlab (width_add hfmX (width_add hfW hfW)) hfmX
  refine uniformlyImplementsOn_eq (uniformlyImplementsOn_seq before post ?_) ?_
  · intro D _
    exact norm_action_of_iso _ (comp_iso _ _ (preIso D) (perm_iso _ (tag_inj (dlogMap D))))
  · intro D _
    exact trial_eq (dlogMap D)
