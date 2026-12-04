-- Prove2me | solution 1 for GlobalTheory.PstLaws.isPotCrys_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:14:14.059766+00:00
-- url     : https://prove2.me/submissions/7f52397e-b38a-4285-9113-a64787d8d177

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSstResToOfIsPst
import Definitions.hex_ed.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTopologicalClosureZpowersSupInertia
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Theorems.hex_93.hex_97.Thm_GlobalTheory_PstLaws_isCrys_of_isSst
import Theorems.hex_97.hex_14.Thm_GlobalTheory_PstLaws_monV_eq_zero_of_isCrys
import Theorems.hex_cd.hex_01.Thm_GlobalTheory_PstLaws_isPst_resTo_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2d.hex_61.Thm_GlobalTheory_PstSst_isSst_resTo_of_isPst
import Theorems.hex_83.hex_80.Thm_GlobalTheory_Pst_Dpst_resTo
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.Pst
open GlobalTheory GlobalTheory.PstLaws
variable {l : ℕ} [Fact l.Prime]
variable (P : LocPrime l) {K LL : FinExt l} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V)
variable [FiniteDimensional ↥LL.1 V]
namespace GlobalTheory.PstLaws
theorem _root_.solution (hV : IsPst P ρ) :
    (∃ (K' : FinExt l) (h : K.1 ≤ K'.1), IsCrys (P.PD K') (resTo ρ h)) ↔ monD P ρ = 0 := by
  constructor
  · rintro ⟨K', h, hc⟩
    exact LinearMap.ext fun x => Subtype.ext (monV_eq_zero_of_isCrys P (resTo ρ h)
      ((isPst_resTo_iff P ρ h).mpr hV) hc x ((Dpst_resTo P ρ h).ge x.2))
  · intro hN
    obtain ⟨K', h, H⟩ := GlobalTheory.PstSst.isSst_resTo_of_isPst l P K LL V ρ hV
    exact ⟨K', h, isCrys_of_isSst P _ (H K' h le_rfl) fun x hx =>
      congrArg Subtype.val (LinearMap.congr_fun hN ⟨x, (Dpst_resTo P ρ h).le hx⟩)⟩
end GlobalTheory.PstLaws
