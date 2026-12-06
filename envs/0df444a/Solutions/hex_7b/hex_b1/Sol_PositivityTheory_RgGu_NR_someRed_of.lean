-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.someRed_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:11.75549+00:00
-- url     : https://prove2.me/submissions/c4037e9c-038c-4119-8d8e-ff78190bb4b0

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_d0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocallyConstantModulus
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_07.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_SomeRed
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Theorems.hex_65.hex_ba.Thm_GlobalTheory_CentralExponent_exists_nabs_lt_one
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_LocGL_exists_smooth_hasCentralChar
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_e3.hex_5d.Thm_GlobalTheory_SmGL_UnitInd_isUnitarisable_parInd
import Theorems.hex_e5.hex_a8.Thm_GlobalTheory_SmGL_UnitInd_isUnitarisable_piTensor
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_b8.hex_f9.Thm_PositivityTheory_RgGu_NR_SomeRed_admissible_of_equiv
import Theorems.hex_e6.hex_ce.Thm_PositivityTheory_RgGu_NR_SomeRed_irr_of_equiv
import Theorems.hex_ef.hex_fa.Thm_PositivityTheory_RgGu_NR_SomeRed_sesq_of_equiv
import Theorems.hex_8f.hex_83.Thm_PositivityTheory_RgGu_NR_SomeRed_smooth_of_equiv
import Theorems.hex_5f.hex_26.Thm_PositivityTheory_RgGu_NR_SomeRed_unit_of_equiv
import Theorems.hex_d8.hex_67.Thm_PositivityTheory_RgGu_NR_SomeRed_unit_twist
import Theorems.hex_b4.hex_2d.Thm_PositivityTheory_RgGu_NR_norm_chi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 2000000

section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Invariance
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
end Invariance
end GlobalTheory.LocGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Det
variable {R : Type} [CommRing R]
end Det
end Local
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Det
variable {R : Type} [CommRing R]
end Det
end Local
end GlobalTheory.SmGL
end
end
section
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
open scoped TensorProduct
namespace GlobalTheory.SmGL
section Local
open Matrix
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Local
end GlobalTheory.SmGL
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open SomeRed
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 2000000
theorem solution (h1 : Complementary) (h2 : Compact k) (h3 : Bound k) (h4 : Herm k) (h5 : ProdModel k) :
    SomeRed k := by
  intro x hx hu
  by_contra hcon
  push_neg at hcon
  set d := x.1 with hdd
  have hd2 : ∀ s : ℝ, ∑ a, (![x.nu (-(s : ℂ)), x.nu (s : ℂ)] a).1 = x.1 + x.1 := fun s => by
    simp [Fin.sum_univ_two, IrrGL.nu]
  have hirr : ∀ s : ℝ, 0 ≤ s → (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] (hd2 s)).IsIrreducible := by
    intro s hs
    obtain ⟨N, hd, hi⟩ := hcon s hs
    have e : N = x.1 + x.1 := hd.symm.trans (hd2 s)
    subst e
    exact hi
  let τ := piTensor fun _ : Fin 2 => x.rep
  obtain ⟨K₀, F, hKo, hKc, hF, hFe⟩ := h2 d _ τ
  have hE : ∀ s : ℝ, (F s).Equiv (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] (hd2 s)) := fun s =>
    (hFe s).some.trans (h5 x s (hd2 s)).some.symm
  have hsm : ∀ s : ℝ, IsSmooth (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] (hd2 s)) := fun s => isSmooth_prodIrr _ _
  have hadm : ∀ s : ℝ, 0 ≤ s → IsAdmissible (prodIrr ![x.nu (-(s : ℂ)), x.nu (s : ℂ)] (hd2 s)) := fun s hs =>
    GlobalTheory.CompanionTheory.BZCuspPair.irrAdm k _ _ _ (hsm s) (hirr s hs)
  have hxu : IsUnitarisable τ := GlobalTheory.SmGL.UnitInd.isUnitarisable_piTensor fun _ => hu
  have hU0 : IsUnitarisable (F 0) := by
    refine unit_of_equiv (hFe 0).some.symm (GlobalTheory.SmGL.UnitInd.isUnitarisable_parInd _ (unit_twist hxu _ fun g => ?_))
    rw [norm_chi]
    simp
  have hUs := h1 _ _ K₀ hKo hKc F hF (fun s hs => ⟨admissible_of_equiv (hE s).symm (hadm s hs),
    smooth_of_equiv (hE s).symm (hsm s), irr_of_equiv (hE s).symm (hirr s hs),
    sesq_of_equiv (hE s) (h4 x hu s _ (hd2 s) (hirr s hs))⟩) hU0

  have hd0 : 0 < d := hx.1
  set s : ℝ := (d : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨ω, -, hω⟩ := exists_smooth_hasCentralChar x.2.rep.smooth x.2.rep.irr
  obtain ⟨t, -, ht⟩ := GlobalTheory.CentralExponent.exists_nabs_lt_one k
  have hω1 : ‖(ω t : ℂ)‖ = 1 := by
    obtain ⟨B, b1, b2, b3⟩ := hu
    haveI := GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible x.2.rep.irr
    obtain ⟨v, hv⟩ := exists_ne (0 : x.2.rep.V)
    have e := b3 (Matrix.GeneralLinearGroup.scalar (Fin x.1) t) v v
    rw [hω t v, B.map_smul, LinearMap.smul_apply, (B _).map_smulₛₗ, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Complex.mul_conj'] at e
    have hp := b2 v hv
    have hne : B v v ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
    have e2 : ((‖(ω t : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have := mul_right_cancel₀ hne (e.trans (one_mul _).symm)
      exact_mod_cast this
    have e3 : ‖(ω t : ℂ)‖ ^ 2 = 1 := by exact_mod_cast e2
    have hn := norm_nonneg (ω t : ℂ)
    nlinarith
  let g : Levi k fun _ : Fin 2 => Fin d := ![Matrix.GeneralLinearGroup.scalar (Fin d) t, 1]
  let c : ℂ := (chi k d s g : ℂ) * (ω t : ℂ)
  have hτ : ∀ w, τ g w = (ω t : ℂ) • w := by
    intro w
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have hfun : (fun a : Fin 2 => x.rep (g a) (f a)) = Function.update f 0 ((ω t : ℂ) • f 0) := by
        funext a
        fin_cases a
        · simp [g]
          exact hω t (f 0)
        · simp [g]
      rw [map_smul, piTensor_tprod, hfun, MultilinearMap.map_update_smul, Function.update_eq_self, smul_comm]
    | add a b ha hb => rw [map_add, ha, hb, smul_add]
  have hc : ∀ w, twist τ (chi k d s) g w = c • w := fun w => by
    show (chi k d s g : ℂ) • τ g w = c • w
    rw [hτ, smul_smul]
  have hW : Nontrivial (PiTensorProduct ℂ fun _ : Fin 2 => x.2.rep.V) := by
    by_contra hW
    rw [not_nontrivial_iff_subsingleton] at hW
    have hi := irr_of_equiv (hFe s).some (irr_of_equiv (hE s).symm (hirr s hs0))
    haveI := GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible hi
    obtain ⟨f, f', hff⟩ := exists_pair_ne (IndSp (blk2 d) (twist τ (chi k d s)))
    exact hff (Subtype.ext (Subtype.ext (funext fun _ => Subsingleton.elim _ _)))
  have hb := h3 d _ (twist τ (chi k d s))
    (isSmooth_twist (isSmooth_piTensor fun _ => x.2.rep.smooth)
      (((isSmoothChar_absPow (-(s : ℂ))).detChar.comp _ (continuous_apply 0)).mul
        ((isSmoothChar_absPow (s : ℂ)).detChar.comp _ (continuous_apply 1))))
    (admissible_of_equiv ((hE s).symm.trans (hFe s).some) (hadm s hs0))
    (unit_of_equiv (hFe s).some (hUs s hs0)) t c ht.le hc
  have hdet : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin d) t) = t ^ d := by
    ext
    simp [Matrix.GeneralLinearGroup.scalar]
  have hnp : ∀ m : ℕ, nabs k (t ^ m) = nabs k t ^ m := fun m => by simp [nabs]
  have hn1 : nabs k (1 : kˣ) = 1 := by simp [nabs]
  have htp : 0 < nabs k t := nabs_pos' k t
  have hnc : ‖c‖ = nabs k t ^ (-((d : ℝ) * s)) := by
    simp only [c, norm_mul, hω1, mul_one, norm_chi]
    have e0 : g 0 = Matrix.GeneralLinearGroup.scalar (Fin d) t := rfl
    have e1 : g 1 = 1 := rfl
    rw [e0, e1, hdet, hnp, map_one, hn1, Real.one_rpow, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul htp.le]
    ring_nf
  rw [hnc, ← Real.rpow_add htp] at hb
  have hlt : 1 < nabs k t ^ (-((d : ℝ) * s) + ((d * d : ℕ) : ℝ) / 2) := by
    refine Real.one_lt_rpow_of_pos_of_lt_one_of_neg htp ht ?_
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    rw [hs]
    push_cast
    nlinarith
  linarith
