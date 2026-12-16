-- Prove2me | solution 1 for BurauFaithful.reducedBurau_spec_kernel_power_v2
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T23:22:22.484761+00:00
-- url     : https://prove2.me/submissions/4366047a-31f2-4638-82fd-c06f3884e02d

import Definitions.hex_be.hex_76.Def_burau_red_hom

set_option autoImplicit false
open Matrix BraidsLinksMCG

/- Kernel of the reduced three-strand specialization. Prove2Me statements
   and specialization module by lt9, braid and Burau declarations by LG.
   Uses the quotient model from our accepted 8a0d447f-745b-43fa-8ffe-515b7790a154.
   The normal-form idea also occurs in kaiyue's explanation of submission
   8372c8bc-c594-4ebf-b6b5-d42ba21d6b35. See the prior specialization
   arguments of lt9, including 74e5fb01-ba89-4be2-9075-89ba11bd50ea.
   Here conjugation by T identifies the canonical specialization with the
   positive-word model. Alexander Richard Towell (queelius) with Shannon
   (OpenAI Codex, GPT-6) and Codex subagents. -/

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
       Matrix.cons_val_fin_one,mul_one,mul_zero,add_zero]
    exact ⟨⟨by omega,by omega,by omega,by omega⟩,by intro h; omega⟩
  | @right w hw ih =>
    obtain ⟨⟨h₀,h₁,h₂,h₃⟩,_⟩ := ih
    rw [map_mul]
    unfold good
    rw [Matrix.SpecialLinearGroup.coe_mul,letterB]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
       Matrix.cons_val_fin_one,mul_one,mul_zero,zero_add]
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

end BQ

namespace BQ
open ModularGroup

theorem specialization : redHom = (MulAut.conj T).toMonoidHom.comp braid := by
  apply PresentedGroup.ext (rels:=braidRels 3)
  intro i
  change PresentedGroup.toGroup redGen_braid (PresentedGroup.of i) =
    MulAut.conj T (PresentedGroup.toGroup respects (PresentedGroup.of i))
  rw [PresentedGroup.toGroup.of,PresentedGroup.toGroup.of,MulAut.conj_apply]
  fin_cases i <;> decide

theorem kernel_closure (x : G3) (hx : redHom x = 1) : x ∈ H := by
  rw [specialization, MonoidHom.comp_apply] at hx
  have hb : braid x = 1 := (MulAut.conj T).injective
    (hx.trans (map_one (MulAut.conj T)).symm)
  apply (QuotientGroup.eq_one_iff x).mp
  apply rho_faithful
  change rho (proj x) = rho 1
  rw [rho_proj,hb,map_one]

/-- Commuting with the two generators suffices for centrality. -/
theorem twist_central (x : G3) : Commute x ((p*q)^6) := by
  let z := p*q*p
  have e : z = q*p*q := rel3
  have left : z*p = q*z := by
    calc
      _ = q*p*q*p := by rw [e]
      _ = _ := by simp only [z, mul_assoc]
  have right : z*q = p*z := by
    calc
      _ = p*(q*p*q) := by simp only [z,mul_assoc]
      _ = _ := by rw [← e]
  have z2 : z^2 = (p*q)^3 := by
    calc
      _ = z*(q*p*q) := by rw [pow_two,← e]
      _ = _ := by simp only [z, pow_succ, pow_zero, one_mul, mul_assoc]
  have hp : p * z^2 = z^2 * p := by
    rw [pow_two, ← mul_assoc p, ← right, mul_assoc, ← left, mul_assoc]
    simp only [z,mul_assoc]
  have hq : q * z^2 = z^2 * q := by
    rw [pow_two, ← mul_assoc q, ← left, mul_assoc, ← right, mul_assoc]
    simp only [z,mul_assoc]
  have hc : x ∈ Subgroup.centralizer ({z^2} : Set G3) := by
    apply PresentedGroup.generated_by (braidRels 3)
    intro i
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    fin_cases i
    · exact hp
    · exact hq
  have hh : Commute x (z^2) := Subgroup.mem_centralizer_singleton_iff.mp hc
  rw [show (6:ℕ)=3*2 by decide,pow_mul, ← z2]
  exact hh.pow_right 2

theorem kernel_power (x : G3) (hx : redHom x = 1) :
    ∃ k : ℤ, x = (p*q) ^ (6*k) := by
  let z := (p*q)^6
  let C := Subgroup.zpowers z
  let : C.Normal := by
    constructor
    intro n hn g
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have h : Commute g (z^k) := (twist_central g).zpow_right k
    rw [h.eq, mul_inv_cancel_right]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k,rfl⟩
  have hs : H ≤ C := Subgroup.normalClosure_le_normal (by
    intro y hy
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact Subgroup.mem_zpowers z)
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp (hs (kernel_closure x hx))
  exact ⟨k,by rw [_root_.zpow_mul, zpow_ofNat]; exact hk.symm⟩

end BQ

end

/- Extension of our previously accepted proof be56350c-e45b-4e31-8a8e-564b3517044d for BurauFaithful.spec_reduced_kernel_le.
   Statement by lt9. The canonical redHom is definitionally equal to redHom3. -/
/-- The converse gives equality of the kernel and the normal closure. -/
theorem BQ.exact_closure (x : BQ.G3) : redHom x = 1 ↔ x ∈ BQ.H := by
  refine ⟨BQ.kernel_closure x,fun h => ?_⟩
  have hx : BQ.braid x = 1 := BQ.killed h
  rw [BQ.specialization,MonoidHom.comp_apply,hx,map_one]

theorem BQ.kernel_eq : redHom.ker = BQ.H :=
  Subgroup.ext fun x => BQ.exact_closure x

/-- The power criterion in both directions. -/
theorem BQ.exact_power (x : BQ.G3) :
    redHom x = 1 ↔ ∃ k : ℤ, x = (BQ.p*BQ.q)^(6*k) := by
  refine ⟨BQ.kernel_power x,?_⟩
  rintro ⟨k,rfl⟩
  apply (BQ.exact_closure _).mpr
  rw [_root_.zpow_mul, zpow_ofNat]
  apply Subgroup.zpow_mem
  exact Subgroup.subset_normalClosure (Set.mem_singleton _)


namespace BQ
noncomputable section

/-- Total signed crossing number, from the defining presentation. -/
def signed : G3 →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (3-1) => Multiplicative.ofAdd (1:ℤ)) (by
    intro r hr
    simp only [braidRels, Set.mem_union] at hr
    rcases hr with ⟨i,j,_,rfl⟩ | ⟨i,j,_,rfl⟩ <;>
      simp only [map_mul,map_inv,FreeGroup.lift_apply_of] <;> group)

lemma signed_twist (k : ℤ) : (signed ((p*q)^(6*k))).toAdd = 12*k := by
  have hp : signed p = Multiplicative.ofAdd (1:ℤ) := PresentedGroup.toGroup.of _
  have hq : signed q = Multiplicative.ofAdd (1:ℤ) := PresentedGroup.toGroup.of _
  rw [map_zpow,map_mul,hp,hq]
  simp
  ring

theorem unique_exponent (x : G3) (hx : redHom x = 1) :
    ∃! k : ℤ, x = (p*q)^(6*k) := by
  obtain ⟨k,he⟩ := (exact_power x).mp hx
  refine ⟨k,he,fun j hj => ?_⟩
  have h := congrArg (fun r => (signed r).toAdd) (he.symm.trans hj)
  change (signed ((p*q)^(6*k))).toAdd = (signed ((p*q)^(6*j))).toAdd at h
  rw [signed_twist,signed_twist] at h
  omega

end
end BQ

theorem solution (β : BraidsLinksMCG.ArtinBraidGroup 3) : redHom β = 1 → (∃ k : ℤ, β = (BraidsLinksMCG.sigma ⟨0, by decide⟩ * BraidsLinksMCG.sigma ⟨1, by decide⟩) ^ (6 * k)) := by
  exact fun hx => (BQ.unique_exponent β hx).exists
