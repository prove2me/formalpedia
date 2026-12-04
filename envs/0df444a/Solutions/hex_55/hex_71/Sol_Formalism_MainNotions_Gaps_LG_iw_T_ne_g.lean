-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LG.iw_T_ne_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:54:46.824161+00:00
-- url     : https://prove2.me/submissions/e8ebaa60-04dc-448d-ae4f-f4ff51c108c6

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_10.hex_d5.Def_Formalism_LocalRingCardinality_SpanPowerMembership_LocAtB
import Definitions.hex_bc.hex_be.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelvsplit
import Definitions.hex_06.hex_12.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SatakeRes
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Theorems.hex_a0.hex_9b.Thm_Formalism_MainNotions_Gaps_LG_iw_one_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits
open scoped TensorProduct
variable {R : Ranks} (H : Host R)
namespace Formalism.MainNotions.Gaps.LG
theorem _root_.solution {T : ℕ} {pz : 𝓞 H.E} {piG : Fin 2 → 𝓞 H.E} (h : LevHyp H T pz piG) (i : Fin 2) :
    T ≠ H.g i := by
  intro hT
  have hpos : 0 < {v : HeightOneSpectrum (𝓞 H.E) | ((H.g i : ℕ) : 𝓞 H.E) ∈ v.asIdeal}.ncard := by
    rw [h.g_split i]; exact Module.finrank_pos
  obtain ⟨w, hw⟩ := (Set.ncard_pos (Set.finite_of_ncard_pos hpos)).1 hpos
  have hw' : ((H.g i : ℕ) : 𝓞 H.E) ∈ w.asIdeal := hw
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (iw_one_mem H h i w.asIdeal hw' (hT ▸ hw')))
end Formalism.MainNotions.Gaps.LG
