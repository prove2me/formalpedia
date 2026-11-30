-- Prove2me | solution 1 for P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___mem_6b9d872b47b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:00:52.150981+00:00
-- url     : https://prove2.me/submissions/b17648b8-8963-4400-a5e5-607db244ba7f

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_a5.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfCoeff
import Theorems.hex_fc.hex_b5.Thm_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_sw_letE
import Theorems.hex_d0.hex_94.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff___alg_5d9a3bb8212c
import Theorems.hex_eb.hex_6d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfCoeff_____87156a65f86f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (i j : ZMod n) {ε : W.EE} (h : ε ∈ EEl W j) :
    pfCoeff_σ W i ε ∈ EEl W (Equiv.swap 0 i j) := by
  rw [pfCoeff_mem_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun δ hδ => ?_⟩
  · rw [← pfCoeff_sw_letE, ← pfCoeff_σ_alg, ← map_mul, h1]
  · rw [pfCoeff_σ_γ, h2 δ hδ]
end Formalism.MainNotions.N.Ln03.Pf
