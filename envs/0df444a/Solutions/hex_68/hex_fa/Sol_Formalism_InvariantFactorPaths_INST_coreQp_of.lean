-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.INST.coreQp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:34.382029+00:00
-- url     : https://prove2.me/submissions/d55a2602-9f5b-475b-87ad-ec9ee31759d2

import Definitions.hex_05.hex_55.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SpreadSquare
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_5d.hex_eb.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwrowLemmas
import Definitions.hex_c9.hex_95.Def_Formalism_ThetaLogCoordinates_SandwichModelDomains_SandwichModelProofs_SwappedHighestWeightNeZero
import Theorems.hex_ba.hex_1e.Thm_Formalism_InvariantFactorPaths_INST_swap_mem_swappedDualWeyl
import Theorems.hex_de.hex_85.Thm_Formalism_InvariantFactorPaths_INST_cor_latData
import Theorems.hex_d5.hex_35.Thm_Formalism_InvariantFactorPaths_INST_cor_W_le_iso
import Theorems.hex_45.hex_9f.Thm_Formalism_InvariantFactorPaths_INST_cor_emb_inj
import Theorems.hex_43.hex_7f.Thm_Formalism_InvariantFactorPaths_INST_cor_delta_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_04.Thm_Formalism_GradedWeylDivisibility_dualWeylMap
import Theorems.hex_4f.hex_a9.Thm_Formalism_InvariantFactorPaths_PW_Top_weylInt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.INST
open Formalism.GradedWeylDivisibility Formalism.GM.M Formalism.GM.DimensionMonotonicity Formalism.InvariantFactorPaths.PW
variable {p : ℕ} [Fact p.Prime] {r n : ℕ}
namespace Formalism.InvariantFactorPaths.INST
theorem _root_.solution (h1 : RowGlOne) (hk : RowGlDiv) (hw : SwpWt) (hP : SwpPol) (hI : SwpInt) : CoreQp := by
  intro p _ r n hn ν hν l hS x hx
  have hXW : cor_emb p r n x ∈ swappedDualWeyl p r n ν :=
    swap_mem_swappedDualWeyl (dualWeylMap ℤ_[p] ℚ_[p] (algebraMap ℤ_[p] ℚ_[p]) r n ν x hx)
  have hXM : cor_emb p r n x ∈ (IntPol p (Fin n × Fin r)).toAddSubgroup :=
    (hI p r n _).mpr ⟨x, rfl⟩
  have h := Formalism.InvariantFactorPaths.PW.Top.weylInt p _ r (GR p r ν) (swappedDualWeyl p r n ν) (IntPol p (Fin n × Fin r)).toAddSubgroup l
    (cor_latData h1 hw hP ν l hS) (fun a => (rowNu ν a : ℤ)) (cor_emb p r n x)
    (cor_W_le_iso h1 hk hw hP hn ν hν hXW) hXM
  obtain ⟨y, hy, hyx⟩ := cor_delta_le hk hI hn ν hν _ h
  have e : ((p : ℚ_[p]) ^ (r.choose 2 * Nat.log p (l + r - 1))) • cor_emb p r n x =
      cor_emb p r n (((p : ℤ_[p]) ^ sExp p r l) • x) := by
    rw [map_smul, ← algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ sExp p r l), map_pow, map_natCast, sExp,
      Nat.choose_two_right]
  rw [e] at hyx
  rw [← cor_emb_inj hyx]
  exact hy
end Formalism.InvariantFactorPaths.INST
