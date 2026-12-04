-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SatGramActL.fundConj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:56:51.540484+00:00
-- url     : https://prove2.me/submissions/33038ae6-3dca-45db-bb6f-ee51079c3d75

import Mathlib
import Definitions.hex_50.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActLStmt
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_8e.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGramActL
import Theorems.hex_4d.hex_36.Thm_Formalism_L2_SG_Pf_SatGramActL_roset_conj
import Theorems.hex_87.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_SatGramActL_roset_conj__82ce454e504b
import Theorems.hex_95.hex_31.Thm_Formalism_L2_SG_TermOp_Vanish_roset_conj
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.NormCut Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SatGramActL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u u' : D.what₂.Word}
namespace Formalism.L2.SG.Pf.SatGramActL
theorem _root_.solution : FundConj := by
  intro D X u u' Λ Λ' x0 β γ hx hβ Ω hΩ
  obtain ⟨hm, hcov, huniq⟩ := hΩ
  refine ⟨?_, fun x => ?_, fun x hx' s hs hsx => ?_⟩
  · exact (measurable_const_mul x0.1⁻¹) hm
  · obtain ⟨s, hs, hsx⟩ := hcov (x0.1⁻¹ * x)
    refine ⟨x0.1 * s * x0.1⁻¹, roset_conj hx hβ γ hs, ?_⟩
    show x0.1⁻¹ * (x0.1 * s * x0.1⁻¹ * x) ∈ Ω
    have e : x0.1⁻¹ * (x0.1 * s * x0.1⁻¹ * x) = s * (x0.1⁻¹ * x) := by group
    rw [e]; exact hsx
  · have hs' := roset_conj' hx hβ γ hs
    have h1 : x0.1⁻¹ * s * x0.1 * (x0.1⁻¹ * x) ∈ Ω := by
      have e : x0.1⁻¹ * s * x0.1 * (x0.1⁻¹ * x) = x0.1⁻¹ * (s * x) := by group
      rw [e]; exact hsx
    have := huniq _ hx' _ hs' h1
    have e2 : s = x0.1 * (x0.1⁻¹ * s * x0.1) * x0.1⁻¹ := by group
    rw [e2, this]; group
end Formalism.L2.SG.Pf.SatGramActL
