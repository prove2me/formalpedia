-- Prove2me | solution 1 for GlobalTheory.SplitHeckeAdj.hecke_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:05:12.52175+00:00
-- url     : https://prove2.me/submissions/89b06a55-3795-4992-85c2-1759431c9c40

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_20.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresDoubleCosetAdjointCommuteStatement
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Theorems.hex_a1.hex_3d.Thm_GlobalTheory_SplitHeckeAdj_idem_unique
import Theorems.hex_76.hex_5e.Thm_GlobalTheory_SplitHeckeAdj_idem_conj
import Theorems.hex_4e.hex_d1.Thm_GlobalTheory_SplitHeckeAdj_suppAt_conj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ac.hex_b2.Thm_GlobalTheory_SplitPlace_suppAt_conj
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitHeckeAdj
variable {D : D7}
namespace GlobalTheory.SplitHeckeAdj
theorem _root_.solution (V : HSp D) {P : Formalism.L2.DIV.Pl D.host.E} {k : ℕ} {α α' : GA D V} {e : Formalism.L2.Theta.AE D}
    (he : IsIdemAt e P) (h : IsHeckeAt V P k α) (h' : IsHeckeAt V (Formalism.DivisionValues.conjPl P) k α') :
    ∃ a ∈ locPart V (KsphC V ∅) e, ∃ b ∈ locPart V (KsphC V ∅) e, α' = a * α⁻¹ * b := by
  obtain ⟨e₁, ϖ, h1, h2, h3, h4⟩ := h
  obtain ⟨e₂, ϖ', h1', h2', h3', h4'⟩ := h'
  obtain rfl := idem_unique V he h1
  have hc := idem_conj V he
  obtain rfl := idem_unique V hc h1'
  have h5 := (((GlobalTheory.T.involution_spherical_hecke_anti V P e₁ he).2.2 ϖ h2 h3).2 k α h4).1
  have h6 : Formalism.DivisionValues.cO _ ϖ ∈ (Formalism.DivisionValues.conjPl P).asIdeal := Ideal.mem_map_of_mem _ h2
  have h7 : Formalism.DivisionValues.cO _ ϖ ∉ (Formalism.DivisionValues.conjPl P).asIdeal ^ 2 := by
    intro hh
    have : (Formalism.DivisionValues.conjPl P).asIdeal ^ 2 = (P.asIdeal ^ 2).map (Formalism.DivisionValues.cO D.host.E) := (Ideal.map_pow _ _ _).symm
    rw [this, Ideal.mem_map_of_equiv] at hh
    obtain ⟨x, hx, hx'⟩ := hh
    exact h3 ((Formalism.DivisionValues.cO D.host.E).injective hx' ▸ hx)
  obtain ⟨a, ha, b, hb, hab⟩ := (((GlobalTheory.T.involution_spherical_hecke_anti V _ _ hc).2.2 _ h6 h7).2 k α⁻¹ h5).2 ϖ' α' h2' h3' h4'
  exact ⟨a, ⟨ha.1, (suppAt_conj V he a).1 ha.2⟩, b, ⟨hb.1, (suppAt_conj V he b).1 hb.2⟩, hab⟩
end GlobalTheory.SplitHeckeAdj
