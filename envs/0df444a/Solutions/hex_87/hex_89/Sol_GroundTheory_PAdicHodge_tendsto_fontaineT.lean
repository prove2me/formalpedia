-- Prove2me | solution 1 for GroundTheory.PAdicHodge.tendsto_fontaineT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:36:41.97213+00:00
-- url     : https://prove2.me/submissions/8b027ec6-4380-4a65-b731-431c7118924d

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_ae.hex_20.Def_GroundTheory_PAdicHodge_BdRSeries
import Definitions.hex_67.hex_80.Def_GroundTheory_PAdicHodge_BdRLattice
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Theorems.hex_7c.hex_dd.Thm_GroundTheory_PAdicHodge_tendsto_seriesEval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝕎𝒪♭" => WittVector p (PreTilt (normInteger ℂ_[p]) p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p)
namespace GroundTheory.PAdicHodge
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) :
    @Filter.Tendsto ℕ 𝔹
      (fun n => ∑ i ∈ Finset.range n,
        algebraMap ℚ 𝔹 (PowerSeries.coeff i (PowerSeries.log ℚ)) * muBdR p ε ^ i)
      Filter.atTop (@nhds 𝔹 (Ideal.adicTopology (maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p))) (fontaineT ε hε)) :=
  tendsto_seriesEval _ _
end GroundTheory.PAdicHodge
