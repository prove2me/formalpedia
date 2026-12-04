-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.integral_five_at_place_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:58:25.86059+00:00
-- url     : https://prove2.me/submissions/963fa10c-7261-4130-83e3-22f7c16247cb

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_f0.hex_76.Thm_Formalism_FourierDecayAlt_P_TBBx5_lattice_poisson
import Theorems.hex_2b.hex_dc.Thm_Formalism_FourierDecayAlt_P_TBBx5_gm_ew_zero
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ)
    (K N : ℕ) (hP : TBB.PosAt p nn F Y N) (hG : GermAt p nn F Y K N) : TBB.BlockGrowthBound p nn F Y K N := by
  intro b s hb hs hbs h hh w hw hN hBdd ω₁ ω₂ z₀ hω
  obtain ⟨hcont, hint, htr⟩ := hG b s hb hs hbs h hh w hw hN hBdd
  set E : ℂ → ℝ := fun z => TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) with hEdef
  have hE0 : ∀ z, 0 ≤ E z := fun z => hP (b + s - 1) w (h ++ [(s, z)]) hw (by omega)
  have hEz : E 0 = 0 := gm_ew_zero p nn F (b + s - 1) w h s
  have hlsc : LowerSemicontinuous E := by
    intro z
    by_cases hz : z = 0
    · subst hz
      intro y hy
      rw [hEz] at hy
      exact Filter.Eventually.of_forall fun z' => lt_of_lt_of_le hy (hE0 z')
    · exact (hcont.continuousAt (isOpen_compl_singleton.mem_nhds hz)).lowerSemicontinuousAt
  refine ⟨fun σ => (Real.pi⁻¹ : ℂ) * ∫ z : ℂ, P5.fsv σ z * (E z : ℂ), ?_, fun σ _ => htr σ⟩
  exact lattice_poisson E hE0 hlsc hint ω₁ ω₂ z₀ hω
end Formalism.FourierDecayAlt.P.TBBx5
