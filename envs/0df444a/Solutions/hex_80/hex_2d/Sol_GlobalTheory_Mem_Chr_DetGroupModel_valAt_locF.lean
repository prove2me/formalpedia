-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.DetGroupModel.valAt_locF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:13:47.78865+00:00
-- url     : https://prove2.me/submissions/69bb6d3f-f3fa-408d-b909-50b9ed131097

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DeterminantCharacterUnitaryApply
import Theorems.hex_7d.hex_1c.Thm_GlobalTheory_Mem_Chr_DetGroupModel_valAt_loc_self
import Theorems.hex_34.hex_cb.Thm_GlobalTheory_Mem_Chr_DetGroupModel_valAt_loc_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.DetGroupModel
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
namespace GlobalTheory.Mem.Chr.DetGroupModel
theorem _root_.solution (w : HeightOneSpectrum (𝓞 H.E)) (v : HeightOneSpectrum (𝓞 H.F)) (k : (H.F)ˣ) :
    open Classical in valAt w (locF H.F v k) = if w.under (𝓞 H.F) = v then w.valuation H.E ((k : H.F) : H.E) else 1 := by
  classical
  unfold locF
  rw [map_prod]
  have hm : ∀ Q, Q ∈ aboveF (L := H.E) H.F v ↔ Q.under (𝓞 H.F) = v := fun Q => by
    unfold aboveF; rw [Set.Finite.mem_toFinset]; rfl
  split_ifs with hw
  · rw [Finset.prod_eq_single w (fun Q _ hQ => valAt_loc_ne hQ.symm _) (fun h => absurd ((hm w).2 hw) h), valAt_loc_self]
    rfl
  · refine Finset.prod_eq_one fun Q hQ => valAt_loc_ne ?_ _
    rintro rfl
    exact hw ((hm _).1 hQ)
end GlobalTheory.Mem.Chr.DetGroupModel
