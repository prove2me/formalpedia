-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange.compUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:49.995045+00:00
-- url     : https://prove2.me/submissions/cbc3d8b8-6508-47e3-920c-d7e6bcd99ae3

import Definitions.hex_3e.hex_63.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_BcBackOffTOfSat
import Definitions.hex_57.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitarisableOfIsSpehOne
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_66.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocCompSplit
import Definitions.hex_6b.hex_b4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_SaturatedBaseChange_SpehSingleFactorEquiv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_DefU_AutSub_isIrreducible_rep
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c4.hex_b1.Thm_GlobalTheory_T_exists_continuous_retraction_onto_unitaryLocalPoints
import Theorems.hex_9b.hex_6e.Thm_GlobalTheory_T_irreducibleRep_isotypic_of_centraliser_factor
import Theorems.hex_43.hex_50.Thm_GlobalTheory_T_splitPlace_unitaryLocalPoints_equiv_GL
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DefiniteBC GlobalTheory.BcSpeh GlobalTheory.LFun GlobalTheory.PRep Formalism.UG
open GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange
namespace PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange
theorem _root_.solution : CompUnique := by
  intro E _ _ _ n π hπ w hw P P' h h'
  let Ψ : GlobalTheory.DefU.AutSub E n := ⟨π, hπ⟩
  obtain ⟨e, he⟩ := GlobalTheory.T.splitPlace_unitaryLocalPoints_equiv_GL E n w hw
  obtain ⟨r, -, -, hr2⟩ := GlobalTheory.T.exists_continuous_retraction_onto_unitaryLocalPoints E n w
  have hcl : ∀ g, cLoc w ((e.symm g : locU n w) : UA E n) = g := fun g => by rw [← he, e.apply_symm_apply]
  let s : GL (Fin n) (w.adicCompletion E) →* UA E n := (locU n w).subtype.comp e.symm.toMulEquiv.toMonoidHom
  have mk : ∀ Q : LocIrr w n, IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) Q.ρ →
      ∃ F : Q.ρ.IntertwiningMap (Ψ.rep.comp s), F ≠ 0 := fun Q ⟨_, f, hf0, hfm, hf⟩ =>
    ⟨⟨f.codRestrict Ψ.V hfm, fun g => LinearMap.ext fun v => Subtype.ext (by
      have := hf (e.symm g) v
      rw [show ((cLoc w).comp (locU n w).subtype) (e.symm g) = g from hcl g] at this
      exact this)⟩, fun h0 => hf0 (LinearMap.ext fun v => congrArg Subtype.val (DFunLike.congr_fun h0 v))⟩
  obtain ⟨F, hF⟩ := mk P h
  obtain ⟨F', hF'⟩ := mk P' h'
  refine (GlobalTheory.T.irreducibleRep_isotypic_of_centraliser_factor (UA E n) (GL (Fin n) (w.adicCompletion E)) Ψ.V P.V P'.V Ψ.rep s P.ρ P'.ρ Ψ.isIrreducible_rep P.irred
    P'.irred (fun g => ⟨e (r g), fun y => ?_⟩) F hF).2 F' hF'
  have : s (e (r g)) = (r g : UA E n) := congrArg Subtype.val (e.symm_apply_apply (r g))
  rw [this]
  exact hr2 g (e.symm y)
end PositivityTheory.AutomorphicGaloisHodgeTate.SaturatedBaseChange
