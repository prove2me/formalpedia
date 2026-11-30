-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.core_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:48:59.477934+00:00
-- url     : https://prove2.me/submissions/e24cfce1-4377-4a34-a56b-12854c08b255

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub
import Theorems.hex_be.hex_0d.Thm_PositivityTheory_HtPt_Sgp_qq_mk
import Theorems.hex_46.hex_0c.Thm_PositivityTheory_HtPt_Sgp_surj_aug
import Theorems.hex_c7.hex_af.Thm_PositivityTheory_HtPt_Sgp_om_bound
import Theorems.hex_03.hex_51.Thm_PositivityTheory_HtPt_Sgp_pow_val_cast
import Theorems.hex_25.hex_42.Thm_PositivityTheory_HtPt_Sgp_val_cast_sub
import Theorems.hex_9f.hex_b1.Thm_PositivityTheory_HtPt_Sgp_cast_pair
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_50.hex_b7.Thm_PositivityTheory_HtPt_Sgp_co_surj
import Theorems.hex_77.hex_c9.Thm_PositivityTheory_HtPt_Sgp_sum_co_sub
import Theorems.hex_50.hex_ba.Thm_PositivityTheory_HtPt_Sgp_sum_cz
import Theorems.hex_2f.hex_68.Thm_PositivityTheory_Xgn_TestGroupPoint_core
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_09.hex_4a.Thm_ReciprocityTheory_PGsh_Up_hasColen_map
import Theorems.hex_a6.hex_c3.Thm_ReciprocityTheory_PGsh_Up_hasLen_of_equiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt


section
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
namespace PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
private theorem hasLen_AFQuot_map_pbE_of_addEquiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (φ : X ≃+ Y) (p : ℕ)
    (M : Submodule R (Y → C)) {c : NNReal} (h : HasLen v R (AFQuot p M) c) :
    HasLen v R (AFQuot p (Submodule.map (pbE (R := R) (C := C) φ : (Y → C) →ₗ[R] (X → C)) M)) c := by
  set P : (Y → C) ≃ₗ[R] (X → C) := pbE φ with hP
  have key : ∀ (SX : Submodule R (X → C)) (SY : Submodule R (Y → C)),
      (∀ y, y ∈ SY ↔ P y ∈ SX) → Submodule.map (P.symm : (X → C) →ₗ[R] (Y → C)) SX = SY := by
    intro SX SY hS
    ext y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, hS]
  have hint : ∀ y : Y → C, y ∈ intFun R Y ↔ P y ∈ intFun R X := by
    intro y
    show (∀ u, ∃ r, algebraMap R C r = y u) ↔ (∀ x, ∃ r, algebraMap R C r = y (φ x))
    exact ⟨fun hy x => hy (φ x), fun hy u => by simpa using hy (φ.symm u)⟩
  have hadd : ∀ y : Y → C, y ∈ addFun R p Y ↔ P y ∈ addFun R p X := by
    intro y
    show (∀ a b : Y, y (a + b) - y a - y b ∈ pInt R p) ↔
      (∀ a b : X, y (φ (a + b)) - y (φ a) - y (φ b) ∈ pInt R p)
    constructor
    · intro hy a b
      rw [map_add]
      exact hy _ _
    · intro hy a b
      have hab := hy (φ.symm a) (φ.symm b)
      simp only [map_add, AddEquiv.apply_symm_apply] at hab
      exact hab
  have hpf : ∀ y : Y → C, y ∈ pFun R p Y ↔ P y ∈ pFun R p X := by
    intro y
    show (∀ u ∈ Set.univ, y u ∈ pInt R p) ↔ (∀ x ∈ Set.univ, y (φ x) ∈ pInt R p)
    exact ⟨fun hy x _ => hy (φ x) trivial, fun hy u _ => by simpa using hy (φ.symm u) trivial⟩
  have hM : ∀ y : Y → C, y ∈ M ↔ P y ∈ Submodule.map (P : (Y → C) →ₗ[R] (X → C)) M := by
    intro y
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  have h1 : Submodule.map (P.symm : (X → C) →ₗ[R] (Y → C)) (linFun R p X) = linFun R p Y := by
    refine key _ _ fun y => ?_
    show y ∈ intFun R Y ⊓ addFun R p Y ↔ P y ∈ intFun R X ⊓ addFun R p X
    rw [Submodule.mem_inf, Submodule.mem_inf, hint, hadd]
  have h2 : Submodule.map (P.symm : (X → C) →ₗ[R] (Y → C))
      (afFun p (Submodule.map (P : (Y → C) →ₗ[R] (X → C)) M) ⊔ pFun R p X) = afFun p M ⊔ pFun R p Y := by
    rw [Submodule.map_sup]
    congr 1
    · refine key _ _ fun y => ?_
      show y ∈ M ⊓ addFun R p Y ↔ P y ∈ Submodule.map (P : (Y → C) →ₗ[R] (X → C)) M ⊓ addFun R p X
      rw [Submodule.mem_inf, Submodule.mem_inf, hM, hadd]
    · exact key _ _ hpf
  let f := P.symm.ofSubmodules (linFun R p X) (linFun R p Y) h1
  have hQ : Submodule.map (f : linFun R p X →ₗ[R] linFun R p Y)
      (Submodule.comap (linFun R p X).subtype
        (afFun p (Submodule.map (P : (Y → C) →ₗ[R] (X → C)) M) ⊔ pFun R p X)) =
      Submodule.comap (linFun R p Y).subtype (afFun p M ⊔ pFun R p Y) := by
    ext ⟨y, hy⟩
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply,
      Submodule.subtype_apply, LinearEquiv.ofSubmodules_symm_apply, ← h2, Submodule.mem_map_equiv]
  exact hasLen_of_equiv (Submodule.Quotient.equiv _ _ f hQ) h
private theorem comp_mem_tens_map_pbE_of_addEquiv {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (φ : X ≃+ Y)
    (M : Submodule R (Y → C)) {K : Y × Y → C} (hK : K ∈ tens M M) :
    (fun z : X × X => K (φ z.1, φ z.2)) ∈
      tens (Submodule.map (pbE (R := R) (C := C) φ : (Y → C) →ₗ[R] (X → C)) M)
        (Submodule.map (pbE (R := R) (C := C) φ : (Y → C) →ₗ[R] (X → C)) M) := by
  have hle : Submodule.map (LinearMap.funLeft R C (Prod.map φ φ)) (tens M M) ≤
      tens (Submodule.map (pbE (R := R) (C := C) φ : (Y → C) →ₗ[R] (X → C)) M)
        (Submodule.map (pbE (R := R) (C := C) φ : (Y → C) →ₗ[R] (X → C)) M) := by
    unfold tens
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨F, ⟨g, hg, h, hh, rfl⟩, rfl⟩
    apply Submodule.subset_span
    exact ⟨pbE φ g, Submodule.mem_map_of_mem hg, pbE φ h, Submodule.mem_map_of_mem hh, rfl⟩
  exact hle (Submodule.mem_map_of_mem hK)
end PositivityTheory.HtPt.Sgp
end
end

set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {p : ℕ} [Fact p.Prime] [IsAlgClosed C] [CharZero C] (hv : v.Integers R) (hp : v (p : C) < 1)
    (hp2 : p ≠ 2) [Fintype (TestPt.NAdd E n p)] [DecidableEq (TestPt.NAdd E n p)]
    (φ : (Ix E n → ZMod p) ≃+ TestPt.NAdd E n p) (hφ : ∀ x, φ (co p x) = mkN p x)
    (AA : HopfOrder (C := C) R (TestPt.NAdd E n p)) (M : Submodule R (TestPt.NAdd E n p → C)) (hM : AA.carrier = M)
    (ht : IsTight v p M) {g : ℕ} (hcard : Fintype.card (Ix E n) = g + g)
    {m : ℕ} [NeZero m] (hm : p ∣ m) (e : (Fin n → 𝓞 E) →+ (Fin n → 𝓞 E) →+ ZMod m)
    {ζ : C} (hζ : IsPrimitiveRoot ζ p)
    (hK : ∃ Kf ∈ tens M M, ∀ x x' : Fin n → 𝓞 E, Kf (mkN p x, mkN p x') = ζ ^ (e x x').val)
    (Dv : M →ₗ[R] LieDualModP p R g) (hD : IsDerAt0 _ Dv)
    (S : Set (Fin g → R)) (hS : Submodule.span R S = ⊤)
    (hs : ∀ u ∈ S, ∃ f : M, f.1 0 = 0 ∧ Dv f = Submodule.Quotient.mk u)
    (ih : (Fin n → 𝓞 E) →+ (Fin g → R))
    (hch : ∀ (x : Fin n → 𝓞 E) (f : M), (∀ x', f.1 (mkN p x') = ζ ^ (e x x').val) →
      Dv f = Submodule.Quotient.mk (ih x))
    (Hm : Matrix (Fin g) (Ix E n) R) (Eg Ei : Matrix (Ix E n) (Ix E n) R)
    (hEt : Egᵀ = -Eg) (hEi : Ei * Eg = 1) (hiso : Hm * Ei * Hmᵀ = 0)
    (hE : ∀ a b, Eg a b - ((e (dl a) (dl b)).val : R) ∈ Ideal.span {(p : R)})
    (hH : ∀ a k, Hm k a - ih (dl a) k ∈ Ideal.span {(p : R)}) :
    ∃ c : R, v (algebraMap R C c) ^ (p - 1) = v (p : C) ∧ (∀ l, c • l ∈ afLat p (hopfPull φ AA).carrier) ∧
      (∀ k, Hm k ∈ afLat p (hopfPull φ AA).carrier) ∧
      (∀ y, y ᵥ* Eg ∈ afLat p (hopfPull φ AA).carrier → ∃ u, Hm *ᵥ y = c • u) ∧
      (∀ u : Fin g → R, ∃ (y : Ix E n → R) (u' : Fin g → R), y ᵥ* Eg ∈ afLat p (hopfPull φ AA).carrier ∧
        Hm *ᵥ y = c • u + (p : R) • u') ∧
      ∀ u : Fin g → R, ∃ x : Ix E n → C,
        (∀ l ∈ afLat p (hopfPull φ AA).carrier, v (∑ j, algebraMap R C (l j) * x j) ≤ 1) ∧
        Hm.map (algebraMap R C) *ᵥ x = fun k => algebraMap R C (u k) := by
  subst hM
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨cA, cN, cO, hA, hN, hO, hAN, hON⟩ := ht
  have hcardN : Fintype.card (Ix E n → ZMod p) = Fintype.card (TestPt.NAdd E n p) :=
    Fintype.card_congr φ.toEquiv
  have hOb : cO ≤ v (p : C) ^ g := om_bound hv AA Dv hD S hS hs hO
  have hOA : cO = cA ^ (p - 1) := by
    have hne : Fintype.card (TestPt.NAdd E n p) ≠ 0 := Fintype.card_ne_zero
    have hpow : cO ^ Fintype.card (TestPt.NAdd E n p) =
        (cA ^ (p - 1)) ^ Fintype.card (TestPt.NAdd E n p) := by
      rw [hON, ← hAN, ← pow_mul, mul_comm]
    exact (pow_left_inj₀ zero_le zero_le hne).1 hpow
  set T : AA.carrier ≃ₗ[R] (hopfPull φ AA).carrier := (pbE φ).submoduleMap AA.carrier with hTdef
  have hT : ∀ (f : (hopfPull φ AA).carrier) (y : TestPt.NAdd E n p), (T.symm f).1 y = f.1 (φ.symm y) := by
    intro f y
    conv_rhs => rw [← T.apply_symm_apply f]
    show _ = (T.symm f).1 (φ (φ.symm y))
    rw [AddEquiv.apply_symm_apply]
  let Dv' : (hopfPull φ AA).carrier →ₗ[R] (Fin g → R ⧸ Ideal.span {(p : R)}) :=
    qq p R g ∘ₗ Dv ∘ₗ T.symm.toLinearMap
  have hD' : IsDerAt0 _ Dv' := by
    intro f f2 h a b hh ha hb
    have hh' : (T.symm h).1 = (T.symm f).1 * (T.symm f2).1 := by
      funext y
      rw [Pi.mul_apply, hT, hT, hT, hh, Pi.mul_apply]
    have ha' : algebraMap R C a = (T.symm f).1 0 := by rw [hT, map_zero, ha]
    have hb' : algebraMap R C b = (T.symm f2).1 0 := by rw [hT, map_zero, hb]
    show qq p R g (Dv (T.symm h)) = a • qq p R g (Dv (T.symm f2)) + b • qq p R g (Dv (T.symm f))
    rw [hD _ _ _ a b hh' ha' hb', map_add, map_smul, map_smul]
  have hsurj : Function.Surjective Dv' := by
    intro w
    obtain ⟨a, ha⟩ := surj_aug Dv S hS hs w
    refine ⟨T (Submodule.inclusion (aug_le AA.carrier) a), ?_⟩
    show qq p R g (Dv (T.symm (T _))) = w
    rw [T.symm_apply_apply]
    exact ha
  obtain ⟨Kf, hKf, hKv⟩ := hK
  have hK' := comp_mem_tens_map_pbE_of_addEquiv φ AA.carrier hKf
  have hfun : (fun z : (Ix E n → ZMod p) × (Ix E n → ZMod p) =>
      ζ ^ (z.1 ⬝ᵥ (Matrix.of fun a b => ZMod.castHom hm (ZMod p) (e (dl a) (dl b))) *ᵥ z.2).val) =
      fun z => Kf (φ z.1, φ z.2) := by
    funext z
    rcases z with ⟨z1, z2⟩
    obtain ⟨x, rfl⟩ := co_surj p z1
    obtain ⟨x', rfl⟩ := co_surj p z2
    simp only [hφ, hKv, cast_pair hm e x x', pow_val_cast hm hζ.pow_eq_one]
  have htens : (fun z : (Ix E n → ZMod p) × (Ix E n → ZMod p) =>
      ζ ^ (z.1 ⬝ᵥ (Matrix.of fun a b => ZMod.castHom hm (ZMod p) (e (dl a) (dl b))) *ᵥ z.2).val) ∈
      tens (hopfPull φ AA).carrier (hopfPull φ AA).carrier := by
    rw [hfun]
    exact hK'
  have hEg : ∀ a b, Eg a b - ((((Matrix.of fun a b => ZMod.castHom hm (ZMod p) (e (dl a) (dl b))) :
      Matrix (Ix E n) (Ix E n) (ZMod p)) a b).val : R) ∈ Ideal.span {(p : R)} := by
    intro a b
    rw [Matrix.of_apply]
    have hsum := Ideal.add_mem _ (hE a b) (val_cast_sub (R := R) hm (e (dl a) (dl b)))
    rwa [sub_add_sub_cancel] at hsum
  have hchar : ∀ (x : Ix E n → ZMod p) (f : (hopfPull φ AA).carrier),
      (∀ z, f.1 z = ζ ^ (x ⬝ᵥ (Matrix.of fun a b => ZMod.castHom hm (ZMod p) (e (dl a) (dl b))) *ᵥ z).val) →
      Dv' f = fun k => Ideal.Quotient.mk (Ideal.span {(p : R)}) (∑ m, Hm k m * ((x m).val : R)) := by
    intro x f hf
    obtain ⟨x0, rfl⟩ := co_surj p x
    have h1 : ∀ x', (T.symm f).1 (mkN p x') = ζ ^ (e x0 x').val := by
      intro x'
      rw [← hφ, hT, AddEquiv.symm_apply_apply, hf, cast_pair hm e x0 x', pow_val_cast hm hζ.pow_eq_one]
    have h2 := hch x0 (T.symm f) h1
    show qq p R g (Dv (T.symm f)) = _
    rw [h2, qq_mk]
    funext k
    rw [Ideal.Quotient.eq]
    have hih : ih x0 k = ∑ m, ih (dl m) k * (cz x0 m : R) := by
      conv_lhs => rw [← sum_cz x0]
      simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
      simp only [zsmul_eq_mul]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hA' := sum_co_sub p (Hm k) x0
    have hB : ∑ m, (Hm k m - ih (dl m) k) * (cz x0 m : R) ∈ Ideal.span {(p : R)} :=
      Ideal.sum_mem _ fun m _ => Ideal.mul_mem_right _ _ (hH m k)
    have heq : ih x0 k - ∑ m, Hm k m * (((co p x0) m).val : R) =
        -(∑ m, Hm k m * (((co p x0) m).val : R) - ∑ m, Hm k m * (cz x0 m : R)) -
          ∑ m, (Hm k m - ih (dl m) k) * (cz x0 m : R) := by
      rw [hih]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [heq]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).2 hA') hB
  exact core hv hp hp2 (hopfPull φ AA) hcard (hasLen_AFQuot_map_pbE_of_addEquiv φ p AA.carrier hA)
    (hasColen_map v φ AA.carrier cN hN) (by rw [hcardN]; exact hAN) (by rw [← hOA]; exact hOb) hζ _ htens
    Dv' hD' hsurj Hm Eg Ei hEt hEi hiso hEg hchar
end PositivityTheory.HtPt.Sgp
