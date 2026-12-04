-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.latS_of_locBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:42:03.100889+00:00
-- url     : https://prove2.me/submissions/e39bb161-efb9-416f-afe0-76043f17b9a5

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
import Theorems.hex_32.hex_ee.Thm_P2M_Formalism_L2_G_RelativeIndexFlags_natCast_smul__7be406cff7b3
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_5f.hex_87.Thm_Formalism_L2_G_natCast_notMem
import Theorems.hex_36.hex_75.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_latS_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal) (Ld : Submodule (𝓞 E) (Fin n → E))
    (B : GL (Fin n) E) (hB : IsLocBasis p (Ld : Set (Fin n → E)) B) :
    latS (F := F) (v.adicCompletion F) (intV E v) Ld = latS (F := F) (v.adicCompletion F) (intV E v) (latB B) := by
  have h1 : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.1 h)
  refine le_antisymm (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_latS_mono v fun x hx => ?_) (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rlv_latS_mono v fun x hx => ?_)
  · obtain ⟨s, hs, h⟩ := (hB x).1 ⟨1, h1, by rw [Nat.cast_one, one_smul]; exact hx⟩
    refine ⟨(s : 𝓞 F), natCast_notMem v hp hv hs, fun a => ?_⟩
    rw [natCast_smul', Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact h a
  · obtain ⟨s, hs, h⟩ := (hB x).2 ⟨1, h1, fun a => by rw [Nat.cast_one, one_mul]; exact hx a⟩
    exact ⟨(s : 𝓞 F), natCast_notMem v hp hv hs, by rw [natCast_smul']; exact h⟩
end Formalism.L2.G.RelativeIndexFlags
