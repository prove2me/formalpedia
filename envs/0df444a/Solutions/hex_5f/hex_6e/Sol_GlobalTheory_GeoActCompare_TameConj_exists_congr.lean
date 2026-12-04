-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.TameConj.exists_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:49.871826+00:00
-- url     : https://prove2.me/submissions/106e46a8-eb0a-4fd3-b079-8d2ab1ef5508

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_10.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitChineseRemainder
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameCharacterFromProduct
import Theorems.hex_c4.hex_e8.Thm_GlobalTheory_GeoActCompare_TameConj_mem_idealHat_of_idS
import Theorems.hex_4f.hex_a0.Thm_GlobalTheory_GeoActCompare_exists_sub_mem
import Theorems.hex_09.hex_df.Thm_GlobalTheory_GeoActCompare_resI_eq_mk_iff
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_c8.hex_83.Thm_GlobalTheory_IdemSupport_mem_intAE_iff
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare GlobalTheory.GeoActCompare.TameConj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.LevelLiftConditions (idealHat CongMod)
open GlobalTheory.IdemSupport (mem_intAE_iff parts_cA finPart_cA_mem)
variable {D : D7}
namespace GlobalTheory.GeoActCompare.TameConj
theorem _root_.solution {I : Ideal (𝓞 D.host.E)} (hI : I ≠ ⊥) (s : LatticeBasisLifts.OAf D)
    {z : Af D.host.F ⊗[D.host.F] D.host.E} (hs : (s : EAf D) = swapAE D z) :
    ∃ a : 𝓞 D.host.E, resI D.host.F I hI s = Ideal.Quotient.mk I a ∧
      z - (1 : Af D.host.F) ⊗ₜ[D.host.F] (a : D.host.E) ∈ idealHat D I := by
  obtain ⟨a, ha⟩ := exists_sub_mem I hI s
  refine ⟨a, (resI_eq_mk_iff I hI s a).2 ha, mem_idealHat_of_idS ha _ ?_⟩
  rw [RingHom.map_sub, ← hs]
  rfl
end GlobalTheory.GeoActCompare.TameConj
