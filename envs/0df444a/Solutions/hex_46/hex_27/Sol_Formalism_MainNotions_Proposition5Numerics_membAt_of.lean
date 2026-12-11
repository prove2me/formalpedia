-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.membAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:00:20.512992+00:00
-- url     : https://prove2.me/submissions/84b1e52b-a95f-46e0-94a8-c384a8271f1d

import Definitions.hex_1b.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ExistsMapOfCoefGe
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembTop
import Theorems.hex_b2.hex_3a.Thm_Formalism_MainNotions_Proposition5Numerics_exists_map_of_coefGe
import Theorems.hex_c4.hex_1d.Thm_Formalism_MainNotions_Proposition5Numerics_membAt_core
import Theorems.hex_02.hex_2b.Thm_Formalism_MainNotions_Proposition5Numerics_support_of_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hDec : RestDecG) (hAlg : RestAlgG) (hDeg : RestDegG) (hLab : RestLabG)
    (p : ℕ) [Fact p.Prime] {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (hk : m + 1 = r + K) (Fr : Frames n' r) (TT : Finset (Fin n'))
    (L₁ L₂ N₁ G' : ℕ) (deg d : Fin n' → ℕ) (Y : ℝ) (cP : ℕ) (hM : MFH p Fr TT L₁ L₂ N₁ G' deg d Y (r + K) cP) :
    MembAt p O hk Fr deg Y N₁ G' cP d := by
  intro J _ Dt dPl dNo ka rho N0 hT hB hNT Gp g1 g2 g4
  obtain ⟨Go, rfl⟩ := exists_map_of_coefGe S Gp g1
  obtain ⟨No, rfl⟩ := exists_map_of_coefGe S N0 hNT.1
  have hMH : MH p O Fr deg Y N₁ G' cP d Dt dPl dNo ka rho No Go :=
    ⟨hT, hB, hNT, g2, fun mo hmo => g4 mo (by rw [support_of_map]; exact hmo)⟩
  exact membAt_core p O hk Fr deg Y N₁ G' cP d Dt rho No Go
    (hDec p O S Fr TT L₁ L₂ N₁ G' deg d Y cP hM J Dt dPl dNo ka rho No Go hMH)
    (hAlg p O S hk Fr TT L₁ L₂ N₁ G' deg d Y cP hM J Dt dPl dNo ka rho No Go hMH)
    (hDeg p O S hk Fr TT L₁ L₂ N₁ G' deg d Y cP hM J Dt dPl dNo ka rho No Go hMH)
    (hLab p O S Fr TT L₁ L₂ N₁ G' deg d Y cP hM J Dt dPl dNo ka rho No Go hMH)
end Formalism.MainNotions.Proposition5Numerics
