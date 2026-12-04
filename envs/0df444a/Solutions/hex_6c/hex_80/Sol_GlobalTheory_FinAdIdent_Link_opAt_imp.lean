-- Prove2me | solution 1 for GlobalTheory.FinAdIdent.Link.opAt_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:49.224934+00:00
-- url     : https://prove2.me/submissions/9cda9893-7baf-4a4a-b26b-0457cbfdd84e

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Definitions.hex_11.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpFullImp
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_FinAdIdent_Corr_lift
import Theorems.hex_ff.hex_75.Thm_GlobalTheory_FinAdIdent_Corr_cosets
import Theorems.hex_4e.hex_83.Thm_GlobalTheory_FinAdIdent_Link_supp
import Theorems.hex_8c.hex_be.Thm_GlobalTheory_FinAdIdent_Link_hecke_imp
import Theorems.hex_48.hex_38.Thm_GlobalTheory_FinAdIdent_Link_level_imp
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}
open GlobalTheory.FinAdIdent.Link
variable {V V' : HSp D} {M : ℕ} {φ : GfC V ≃* GfC V'}
  {J : Matrix (Fin V'.rank) (Fin V.rank) (Af D.host.F ⊗[D.host.F] D.host.E)}
  {J' : Matrix (Fin V.rank) (Fin V'.rank) (Af D.host.F ⊗[D.host.F] D.host.E)} (h : Link V V' M φ J J')
include h
variable {K : Set (GA D V)} {K' : Set (GA D V')} {χ : GA D V → ℂ} {χ' : GA D V' → ℂ} (hK : Corr φ K K')
  (hχ : ∀ g : GfC V, (g : GA D V) ∈ K → χ' (φ g : GA D V') = χ g)
include hK hχ
variable {R : Finset (GA D V)} {R' : Finset (GA D V')} (hR : Corr φ (R : Set (GA D V)) (R' : Set (GA D V')))
include hR
namespace GlobalTheory.FinAdIdent.Link
theorem _root_.solution (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) {P : Pl D.host.E} (hM : (M : 𝓞 D.host.E) ∉ P.asIdeal) {k : ℕ}
    (H : IsHeckeOpAt V K χ S P k R) : IsHeckeOpAt V' K' χ' S P k R' := by
  obtain ⟨e, ϖ, α, hS, he, h1, h2, hk, hJ, hχ1, hα, hRs, hcos⟩ := H
  have hP : IsPrimeIdem P e (e + cA D e) := Or.inl ⟨he, rfl⟩
  obtain ⟨l1, l2, l3⟩ := h.level_imp hK hχ hP hM hJ hχ1
  have hαG : α ∈ GfC V := hα.1
  have hc := Corr.cosets l3 hR (⟨α, hαG⟩⁻¹) hcos
  rw [map_inv] at hc
  refine ⟨e, ϖ, (φ ⟨α, hαG⟩ : GA D V'), hS, he, h1, h2, hk.trans_eq h.rank, l1, l2,
    h.hecke_imp he hM ⟨α, hαG⟩ hα, ?_, hc⟩
  intro γ hγ
  obtain ⟨g, hgR, rfl⟩ := hR.lift hγ
  exact (h.supp _ g).mp (hRs _ hgR)
end GlobalTheory.FinAdIdent.Link
