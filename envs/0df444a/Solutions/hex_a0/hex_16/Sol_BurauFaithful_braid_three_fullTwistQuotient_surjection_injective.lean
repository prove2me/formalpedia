-- Prove2me | solution 1 for BurauFaithful.braid_three_fullTwistQuotient_surjection_injective
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T20:18:05.920371+00:00
-- url     : https://prove2.me/submissions/8a0d447f-745b-43fa-8ffe-515b7790a154

import Definitions.hex_f4.hex_8b.Def_BurauFaithful_UnreducedBurau

set_option autoImplicit false

open Matrix BraidsLinksMCG

/- The full-twist quotient of B₃. Prove2Me formalization by lt9,
   platform definitions by LG. See Birman, Braids, Links, and Mapping
   Class Groups §3.3 and Coxeter–Moser, Generators and Relations for
   Discrete Groups. Compare kaiyue's normal form in the explanation of
   Prove2Me submission 8372c8bc-c594-4ebf-b6b5-d42ba21d6b35.
   Here the signed middle blocks become positive integral matrices.
   The final Hopfian argument factors reductions modulo n through a
   surjective endomorphism. Alexander Richard Towell (queelius),
   with Shannon (OpenAI Codex, GPT-6) and Codex subagents. -/
noncomputable section

namespace BQ
open ModularGroup

abbrev MatGroup := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev G3 := ArtinBraidGroup 3
abbrev p : G3 := sigma (n:=3) ⟨0,by decide⟩
abbrev q : G3 := sigma (n:=3) ⟨1,by decide⟩
abbrev H := Subgroup.normalClosure ({(p*q)^6} : Set G3)
abbrev Q := G3 ⧸ H
def proj : G3 →* Q := QuotientGroup.mk' H
def rQ : Q := proj (p*q)
def sQ : Q := proj (p*q*p)

theorem rel3 : p*q*p = q*p*q := by
  let a := FreeGroup.of (⟨0,by decide⟩ : Fin (3-1))
  let b := FreeGroup.of (⟨1,by decide⟩ : Fin (3-1))
  have h : a*b*a*(b*a*b)⁻¹ ∈ braidRels 3 :=
    Or.inr ⟨⟨0,by decide⟩,⟨1,by decide⟩,rfl,rfl⟩
  have hv := PresentedGroup.one_of_mem h
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_mul,map_mul] at hv
  exact hv

theorem sq_cube : sQ ^ 2 = rQ ^ 3 := by
  unfold sQ rQ
  rw [← map_pow,← map_pow,pow_two, show (p*q*p)*(p*q*p) = (p*q*p)*(q*p*q)
        from congrArg (fun z => p*q*p*z) rel3]
  simp only [pow_succ,pow_zero,one_mul,mul_assoc]

theorem four : sQ ^ 4 = 1 := by
  have hr : rQ ^ 6 = 1 := by
    unfold rQ
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_singleton _))
  rw [show (4:ℕ)=2*2 from rfl,pow_mul,sq_cube,← pow_mul]
  exact hr

theorem qgen : Subgroup.closure ({sQ,rQ} : Set Q) = ⊤ := by
  let C := Subgroup.closure ({sQ,rQ} : Set Q)
  have hs : sQ ∈ C := Subgroup.subset_closure (by simp)
  have hr : rQ ∈ C := Subgroup.subset_closure (by simp)
  have hp : proj p ∈ C := by
    have h : (rQ)⁻¹ * sQ = proj p := by
      unfold rQ sQ
      rw [map_mul proj (p*q),inv_mul_cancel_left]
    rw [← h]
    exact C.mul_mem (C.inv_mem hr) hs
  have hq : proj q ∈ C := by
    have h : (proj p)⁻¹ * rQ = proj q := by rw [rQ,map_mul,inv_mul_cancel_left]
    rw [← h]
    exact C.mul_mem (C.inv_mem hp) hr
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
  change x ∈ C.comap proj
  apply PresentedGroup.generated_by (braidRels 3) (C.comap proj)
  intro i
  fin_cases i
  · exact hp
  · exact hq

def X : MatGroup := ⟨!![1,-1;0,1],by decide⟩
def Y : MatGroup := ⟨!![1,0;1,1],by decide⟩

theorem XYX : X * Y * X = S := by decide
theorem YXY : Y * X * Y = S := by decide
theorem XY : X * Y = S * T := by decide
theorem XY_six : (X*Y)^6 = 1 := by decide

def gen (i : Fin (3-1)) : MatGroup := if i.val = 0 then X else Y

theorem respects (w) (hw : w ∈ braidRels 3) : FreeGroup.lift gen w = 1 := by
  rcases hw with ⟨i,j,h,rfl⟩|⟨i,j,h,rfl⟩
  · fin_cases i <;> fin_cases j <;> norm_num at h
  · have hi : i = ⟨0,by decide⟩ := by apply Fin.ext; simp; omega
    have hj : j = ⟨1,by decide⟩ := by apply Fin.ext; simp; omega
    subst i j
    simp only [map_mul,map_inv,FreeGroup.lift_apply_of]
    exact mul_inv_eq_one.mpr (XYX.trans YXY.symm)

def braid : G3 →* MatGroup := PresentedGroup.toGroup respects
theorem braid_p : braid p = X := PresentedGroup.toGroup.of respects (x:=⟨0,by decide⟩)
theorem braid_q : braid q = Y := PresentedGroup.toGroup.of respects (x:=⟨1,by decide⟩)

theorem killed : H ≤ braid.ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  change (p*q)^6 ∈ braid.ker
  rw [MonoidHom.mem_ker,map_pow,map_mul,braid_p,braid_q,XY_six]

def rho : Q →* MatGroup := QuotientGroup.lift H braid killed

theorem rho_proj (x) : rho (proj x) = braid x := QuotientGroup.lift_mk H killed x
theorem rho_s : rho sQ = S := by rw [sQ,rho_proj,map_mul,map_mul,braid_p,braid_q,XYX]
theorem rho_r : rho rQ = S*T := by rw [rQ,rho_proj,map_mul,braid_p,braid_q,XY]

theorem rho_onto : Function.Surjective rho := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← SpecialLinearGroup.SL2Z_generators,Subgroup.closure_le]
  intro m hm
  have hS : S ∈ rho.range := ⟨sQ,rho_s⟩
  have hR : S*T ∈ rho.range := ⟨rQ,rho_r⟩
  rcases hm with rfl | hm
  · exact hS
  · obtain rfl := Set.mem_singleton_iff.mp hm
    exact (show S⁻¹*(S*T) = T from inv_mul_cancel_left _ _) ▸
      rho.range.mul_mem (rho.range.inv_mem hS) hR

end BQ

namespace BQ
open Matrix
private abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

private theorem through {G H : Type*} [Group G] [Group H] [Finite (G →* H)]
    (f : G →* G) (hf : Function.Surjective f) (p : G →* H) : ∃ q : G →* H, q.comp f = p := by
  let r : (G →* H) → (G →* H) := fun q => q.comp f
  have hinj : Function.Injective r := by
    intro g h eq
    ext y
    obtain ⟨x, rfl⟩ := hf y
    exact DFunLike.congr_fun eq x
  exact (Finite.injective_iff_surjective.mp hinj) p


private theorem gen_fin (hgen : Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL) = ⊤)
    (G : Type*) [Group G] [Finite G] : Finite (SL →* G) := by
  apply Finite.of_injective (fun g : SL →* G => (g ModularGroup.S, g ModularGroup.T))
  intro g h heq
  apply MonoidHom.eq_of_eqOn_dense hgen
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact congrArg Prod.fst heq
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ (show g ModularGroup.T = h ModularGroup.T from congrArg Prod.snd heq)

private theorem separate (x y : ℤ) (h : ∀ n : ℕ, 0 < n → (x : ZMod n) = (y : ZMod n)) :
    x = y := by
  let n := (x - y).natAbs + 1
  have hs : ((x - y : ℤ) : ZMod n) = 0 := by rw [Int.cast_sub, h n (Nat.succ_pos _), sub_self]
  have hd : (n : ℤ) ∣ x - y := (CharP.intCast_eq_zero_iff (ZMod n) n _).mp hs
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    rw [Int.natAbs_natCast]
    exact Nat.lt_succ_self _))

/-- Finite reductions through any surjection separate all matrix entries. -/
theorem hopf
    (f : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hf : Function.Surjective f) : Function.Injective f := by
  intro x y eq
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply separate
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  let p : SL →* SpecialLinearGroup (Fin 2) (ZMod n) :=
    SpecialLinearGroup.map (Int.castRingHom (ZMod n))
  let : Finite (SL →* SpecialLinearGroup (Fin 2) (ZMod n)) :=
    gen_fin SpecialLinearGroup.SL2Z_generators _
  obtain ⟨q, hq⟩ := through f hf p
  have heq : p x = p y := by rw [← hq, MonoidHom.comp_apply, MonoidHom.comp_apply, eq]
  exact congrArg (fun z : SpecialLinearGroup (Fin 2) (ZMod n) => z.val i j) heq

end BQ

namespace BQ

variable {G : Type*} [Group G]

/-- Products of the two positive letters, formed by appending on the right. -/
inductive Positive (s r : G) : G → Prop where
  | one : Positive s r 1
  | left {w} : Positive s r w → Positive s r (w * (s^2 * s * r))
  | right {w} : Positive s r w → Positive s r (w * (s^2 * s * r^2))

/-- Leave the exponent of the central factor unrestricted until the end. -/
private def Word (s r g : G) : Prop :=
  ∃ (a i j : ℕ) (w : G), i < 3 ∧ j < 2 ∧ Positive s r w ∧
    g = (s^2)^a * r^i * w * s^j

private lemma carry {s r w : G} (he : s^2 = r^3) (hw : Positive s r w) (a i : ℕ) :
    (s^2)^a * r^i * w * s^2 = (s^2)^(a+1) * r^i * w := by
  have hs : Commute s (s^2) := (Commute.refl s).pow_right _
  have hr : Commute r (s^2) := by
    rw [he]
    exact (Commute.refl r).pow_right _
  have hz := Commute.refl (s^2)
  have h : Commute w (s^2) := by
    induction hw with
    | one => exact Commute.one_left _
    | left _ ih => exact ih.mul_left ((hz.mul_left hs).mul_left hr)
    | right _ ih => exact ih.mul_left ((hz.mul_left hs).mul_left (hr.pow_left _))
  rw [(((hz.pow_left a).mul_left (hr.pow_left i)).mul_left h).eq, pow_succ' (s^2) a]
  simp only [mul_assoc]

private lemma append_s {s r g : G} (he : s^2 = r^3) (h : Word s r g) :
    Word s r (g * s) := by
  obtain ⟨a, i, j, w, hi, hj, hw, rfl⟩ := h
  interval_cases j
  · exact ⟨a, i, 1, w, hi, by decide, hw, by simp⟩
  · refine ⟨a+1, i, 0, w, hi, by decide, hw, ?_⟩
    rw [pow_one, pow_zero, mul_one, mul_assoc _ s s, ← pow_two, carry he hw]

private lemma append_r {s r g : G} (he : s^2 = r^3) (hc : s^4 = 1) (h : Word s r g) :
    Word s r (g * r) := by
  obtain ⟨a, i, j, w, hi, hj, hw, rfl⟩ := h
  interval_cases j
  · rw [pow_zero, mul_one]
    cases hw with
    | one =>
      by_cases h' : i+1 < 3
      · refine ⟨a, i+1, 0, 1, h', by decide, .one, ?_⟩
        simp only [pow_zero, mul_one, pow_succ r i, mul_assoc]
      · have hi' : i+1 = 3 := by omega
        refine ⟨a+1, 0, 0, 1, by decide, by decide, .one, ?_⟩
        simp only [pow_zero, mul_one]
        rw [mul_assoc, ← pow_succ, hi', ← he, pow_succ (s^2) a]
    | left h' =>
      refine ⟨a, i, 0, _, hi, by decide, h'.right, ?_⟩
      simp only [pow_zero, mul_one, pow_two, mul_assoc]
    | right h' =>
      refine ⟨a, i, 1, _, hi, by decide, h', ?_⟩
      have e : s^2 * s * r^2 * r = s := by
        rw [mul_assoc _ (r^2) r, ← pow_succ r 2, ← he]
        calc
          _ = s^4 * s := by group
          _ = s := by rw [hc, one_mul]
      rw [pow_one, mul_assoc _ _ r, mul_assoc _ _ r, e]
      simp only [mul_assoc]
  · refine ⟨a+1, i, 0, _, hi, by decide, hw.left, ?_⟩
    have hz : s^2 * s^2 = 1 := by rw [← pow_add]; exact hc
    rw [pow_one, pow_zero, mul_one]
    calc
      _ = ((s^2)^a * r^i * w * s^2 * s^2) * s * r := by
        rw [mul_assoc _ (s^2) (s^2), hz, mul_one]
      _ = _ := by rw [carry he hw]; simp only [mul_assoc]

/-- Existence of a positive middle word and bounded end factors for
the presentation with a common central involution. -/
theorem normal (s r : G) (he : s^2 = r^3) (hc : s^4 = 1)
    (hg : Subgroup.closure ({s,r} : Set G) = ⊤) (g : G) :
    ∃ (a i j : ℕ) (w : G), a < 2 ∧ i < 3 ∧ j < 2 ∧ Positive s r w ∧
      g = (s^2)^a * r^i * w * s^j := by
  have hs : s⁻¹ = s^3 := by
    calc
      _ = s^4 * s⁻¹ := by rw [hc, one_mul]
      _ = _ := by group
  have h6 : r^6 = 1 := by
    rw [show (6 : ℕ) = 3+3 by rfl, pow_add, ← he, ← pow_add]
    exact hc
  have hr : r⁻¹ = r^5 := by
    calc
      _ = r^6 * r⁻¹ := by rw [h6, one_mul]
      _ = _ := by group
  have hmem : g ∈ Subgroup.closure ({s,r} : Set G) := by rw [hg]; exact Subgroup.mem_top _
  have step : ∀ w, Word s r w → Word s r (w*g) ∧ Word s r (w*g⁻¹) := by
    induction hmem using Subgroup.closure_induction with
    | mem x hx =>
      intro w hw
      rcases Set.mem_insert_iff.mp hx with h | h
      · subst x
        rw [hs]
        refine ⟨append_s he hw, ?_⟩
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
          append_s he (append_s he (append_s he hw))
      · have e : x = r := h
        subst x
        rw [hr]
        refine ⟨append_r he hc hw, ?_⟩
        simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
          append_r he hc (append_r he hc (append_r he hc (append_r he hc (append_r he hc hw))))
    | one => intro w hw; simpa using hw
    | mul x y _ _ ih ik =>
      intro w hw
      rw [← mul_assoc, _root_.mul_inv_rev, ← mul_assoc]
      exact ⟨(ik _ (ih w hw).1).1, (ih _ (ik w hw).2).2⟩
    | inv x _ ih =>
      intro w hw
      rw [inv_inv]
      exact (ih w hw).symm
  have h1 : Word s r 1 := ⟨0, 0, 0, 1, by decide, by decide, .one, by simp⟩
  have h : Word s r g := by simpa only [one_mul] using (step 1 h1).1
  obtain ⟨a, i, j, w, hi, hj, hw, e⟩ := h
  refine ⟨a % 2, i, j, w, Nat.mod_lt _ (by decide), hi, hj, hw, ?_⟩
  have hz : (s^2)^2 = 1 := by rw [← pow_mul]; exact hc
  have ha : (s^2)^a = (s^2)^(a % 2) := by
    calc
      _ = (s^2)^(a % 2 + 2*(a/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add, pow_mul, hz, one_pow, mul_one]
  rw [e, ha]

end BQ

namespace BQ
open ModularGroup

private abbrev good (U : MatGroup) : Prop :=
  1 ≤ U.val 0 0 ∧ 0 ≤ U.val 0 1 ∧ 0 ≤ U.val 1 0 ∧ 1 ≤ U.val 1 1

private theorem letterA : (rho (sQ^2 * sQ * rQ)).val = !![1,1;0,1] := by
  rw [map_mul,map_mul,map_pow,rho_s,rho_r]
  decide

private theorem letterB : (rho (sQ^2 * sQ * rQ^2)).val = !![1,0;1,1] := by
  rw [map_mul,map_mul,map_pow,map_pow,rho_s,rho_r]
  decide

/-- Every nonempty positive word has positive off-diagonal sum. -/
private theorem cone {w : Q} (h : Positive sQ rQ w) :
    good (rho w) ∧ ((rho w).val 0 1 + (rho w).val 1 0 = 0 → w = 1) := by
  induction h with
  | one => rw [map_one]; exact ⟨by decide, fun _ => rfl⟩
  | @left w hw ih =>
    obtain ⟨⟨h₀,h₁,h₂,h₃⟩,_⟩ := ih
    rw [map_mul]
    unfold good
    rw [Matrix.SpecialLinearGroup.coe_mul,letterA]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one,mul_one,mul_zero,add_zero,zero_add]
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by intro h; omega⟩
  | @right w hw ih =>
    obtain ⟨⟨h₀,h₁,h₂,h₃⟩,_⟩ := ih
    rw [map_mul]
    unfold good
    rw [Matrix.SpecialLinearGroup.coe_mul,letterB]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one,mul_one,mul_zero,add_zero,zero_add]
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by intro h; omega⟩

private theorem endpoints (a i j : ℕ) (ha : a < 2) (hi : i < 3) (hj : j < 2)
    (h : good (((S^2)^a * (S*T)^i)⁻¹ * (S^j)⁻¹)) : a = 0 ∧ i = 0 ∧ j = 0 := by
  revert h
  interval_cases a <;> interval_cases i <;> interval_cases j <;> decide

theorem rho_faithful : Function.Injective rho := by
  apply (MonoidHom.ker_eq_bot_iff rho).mp
  apply bot_unique
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  obtain ⟨a,i,j,w,ha,hi,hj,hw,rfl⟩ := normal sQ rQ sq_cube four qgen x
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,rho_s,rho_r] at hx
  have ew : rho w = ((S^2)^a * (S*T)^i)⁻¹ * (S^j)⁻¹ := by
    calc
      _ = ((S^2)^a * (S*T)^i)⁻¹ * (((S^2)^a * (S*T)^i * rho w) * S^j) * (S^j)⁻¹ := by
        rw [← mul_assoc _ _ (S^j), inv_mul_cancel_left, mul_inv_cancel_right]
      _ = _ := by rw [hx,mul_one]
  obtain ⟨hpos,hid⟩ := cone hw
  rw [ew] at hpos
  obtain ⟨rfl,rfl,rfl⟩ := endpoints a i j ha hi hj hpos
  simp only [pow_zero, one_mul, mul_one] at hx
  have hw1 := hid (by rw [hx]; decide)
  simp [hw1]

theorem onto_injective (φ : Q →* MatGroup) (hφ : Function.Surjective φ) :
    Function.Injective φ := by
  let e : Q ≃* MatGroup := MulEquiv.ofBijective rho ⟨rho_faithful,rho_onto⟩
  have h : Function.Injective (φ.comp e.symm.toMonoidHom) :=
    hopf _ (hφ.comp e.symm.surjective)
  intro x y heq
  apply e.injective
  apply h
  simpa using heq
end BQ

end

theorem solution
    (φ : (BraidsLinksMCG.ArtinBraidGroup 3 ⧸
        Subgroup.normalClosure
          ({(BraidsLinksMCG.sigma (n := 3) ⟨0, by decide⟩ *
              BraidsLinksMCG.sigma (n := 3) ⟨1, by decide⟩) ^ 6} :
            Set (BraidsLinksMCG.ArtinBraidGroup 3))) →*
      Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hφ : Function.Surjective φ) : Function.Injective φ := by
  exact BQ.onto_injective φ hφ
