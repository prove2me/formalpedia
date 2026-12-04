-- Prove2me | solution 1 for P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___0ca4b0af7f8b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:15:17.257305+00:00
-- url     : https://prove2.me/submissions/0f1e9d47-b897-4917-8656-711ddc26fa7d

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Theorems.hex_b2.hex_bc.Thm_GlobalTheory_HWL_Cmp_OpenDisc_prim_pow
import Theorems.hex_4d.hex_19.Thm_GlobalTheory_HWL_Cmp_OpenDisc_lev_pi
import Theorems.hex_de.hex_ed.Thm_GlobalTheory_HWL_Cmp_OpenDisc_rescale_pt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_62.Thm_GlobalTheory_HWL_ExpSub_conv_isExp_subst
import Theorems.hex_53.hex_80.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
set_option maxHeartbeats 1600000
namespace GlobalTheory.HWL.Cmp.OpenDisc
theorem _root_.solution {R : WSer Γ} (h : LevExp R) (g : Γ.Gam) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K)))
    (ζ : ↥LL.1) (j a : ℕ) (hζ : IsPrimitiveRoot ζ ((P.PD K).p ^ j))
    (hv : (j : WithTop ℚ) ≤ P.v LL (algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ g : ↥(OL LL)) - (a : ↥LL.1)))
    (f : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) (e : PowerSeries ↥LL.1) (hf : Conv (f i))
    (he : IsExp (ζ ^ a) (f i) e) :
    Conv (γL R g f i) ∧ IsExp ζ (γL R g f i)
      (PowerSeries.rescale (algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ g : ↥(OL LL))) e) := by
  have hζ' : ∃ j : ℕ, IsPrimitiveRoot ζ (l ^ j) := ⟨j, by rwa [P.PD_p] at hζ⟩
  have h1 := h i ζ hζ' (letγ (R.γ₀ g) letπ)
  have h4 := R.lev_Γ g i ζ _ j a hζ hv rfl letπ
  rw [h4, lev_pi h i (prim_pow hζ' a), rescale_pt] at h1
  have h2 : IsExp ζ (PowerSeries.map (algebraMap ↥(OL LL) ↥LL.1) (R.γ₀ g PowerSeries.X)) _ := h1
  have h3 := ExpSub.conv_isExp_subst l LL ζ (ζ ^ a) (algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ g : ↥(OL LL)))
    (R.γ₀ g PowerSeries.X) (norm_sub_one_lt hζ') (norm_sub_one_lt (prim_pow hζ' a)) (R.γ₀_X g).1 h2 _ e hf he
  have h5 := congrFun (γL_apply R g f) i
  rw [h5]
  exact h3
end GlobalTheory.HWL.Cmp.OpenDisc
