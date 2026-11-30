-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.lattice_mass_of_row_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:56:46.412671+00:00
-- url     : https://prove2.me/submissions/6a7ee82e-d45b-4921-b662-54d42962b72b

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_3c.hex_b1.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_IdealsOfNormEqIndexSet
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Theorems.hex_f9.hex_de.Thm_Formalism_MainNotions_BridgeLemma_massS_pos
import Theorems.hex_85.hex_65.Thm_Formalism_HermitianLatticeCounting_P_powSubOneIdentities
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (u : D.what₂.Word)
    (h : (Tu D u).Prime → 3 ≤ Tu D u → SplitsCompletely (E := D.host.E) (Tu D u) →
      ∀ F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u →
      ∀ s : Finset (LatV D), IsRowReps D F0 s →
        massRows D F0 s = massS D D.R.k * ((Tu D u : ℝ) ^ D.R.k - 1) ^ D.R.f ∧
        ∀ Λ : LatV D, IsRowLat D F0 Λ →
          Formalism.HermitianLatticesTheory.mass (D.sp.X 0).hT (L0X D Λ (lf D F0)) = massRows D F0 s / ((Tu D u : ℝ) - 1) ^ D.R.f) :
    VanishingOnXAndXPlusMass.PointsLemma D u := by
  intro hT h3 hsp F0 he hz s hs
  obtain ⟨e1, e2⟩ := h hT h3 hsp F0 he hz s hs
  refine ⟨e1, fun Λ hΛ => ⟨e2 Λ hΛ, ?_⟩⟩
  rw [e2 Λ hΛ, e1]
  have hk : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have ha := (Formalism.HermitianLatticeCounting.P.powSubOneIdentities (Tu D u) D.R.k D.R.f (by omega) hk).2
  rw [div_pow] at ha
  have hN : NT D u = (Tu D u : ℝ) ^ D.R.f := rfl
  rw [hN, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ha (massS_pos D D.R.k).le
end Formalism.MainNotions.BridgeLemma
