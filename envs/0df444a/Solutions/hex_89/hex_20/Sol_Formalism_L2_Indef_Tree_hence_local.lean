-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.hence_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:45:20.594831+00:00
-- url     : https://prove2.me/submissions/6bc605c4-320f-41ee-9654-b2588db43c89

import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_ae.hex_67.Def_Formalism_LocalToGlobal_ExponentGrids_ExponentGridsProofs_GridSquaresIndexEstimate
import Definitions.hex_70.hex_67.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlobIncl
import Definitions.hex_e9.hex_40.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalGlobalInclusion_SmulMemIdealSmul
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Theorems.hex_c1.hex_32.Thm_Formalism_L2_Indef_Tree_smulK_mem_idealSmul
import Theorems.hex_58.hex_d3.Thm_Formalism_L2_Indef_Tree_unit_at_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Finset
open Formalism.DivisionValues (vw lw meanLog matLat)
open Formalism.PairingDivisionLocalBalance (Pl wt HtLe meanInf)
open Formalism.HN (muMaxDef htMap)
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open PI.LocGlobInclWork
namespace Formalism.L2.Indef.Tree
theorem _root_.solution {D nV dQ n : ℕ} (w : Pl K) (RR : Submodule (𝓞 K) (Fin D → K)) (ι : Matrix (Fin D) (Fin dQ) K)
    (Pq : Matrix (Fin dQ) (Fin nV) K) (Mt : Submodule (𝓞 K) (Fin nV → K)) (Ψ : Matrix (Fin n) (Fin D) K)
    (v : Matrix (Fin n) (Fin nV) K) (M : Submodule (𝓞 K) (Fin n → K)) (c : K) (hc : c ≠ 0) (δ : ℤ)
    (hRR : Formalism.HermitianLatticesTheory.localization₂ w.asIdeal RR = Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat ι (matLat Pq Mt)))
    (heq : Ψ * ι * Pq = c⁻¹ • v)
    (hFP : Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat v Mt) ≤ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
        (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-δ) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) M)) :
    Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (RR.map ((Matrix.mulVecLin Ψ).restrictScalars (𝓞 K))) ≤
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Formalism.HermitianLatticesTheory.idealSmul
        (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-(vw w c + δ)) :
          FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) M) := by
  intro y hy
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ w.asIdeal.primeCompl,
      s • y ∈ RR.map ((Matrix.mulVecLin Ψ).restrictScalars (𝓞 K)) := hy
  obtain ⟨r, hr, hry⟩ := Submodule.mem_map.mp hsy
  have hr' : r ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat ι (matLat Pq Mt)) := by
    rw [← hRR]
    exact (⟨1, Submonoid.one_mem _, by rw [one_smul]; exact hr⟩ : ∃ s ∈ w.asIdeal.primeCompl, s • r ∈ RR)
  obtain ⟨s1, hs1, hs1r⟩ : ∃ s ∈ w.asIdeal.primeCompl, s • r ∈ matLat ι (matLat Pq Mt) := hr'
  have hs1r' : s1 • r ∈ (matLat Pq Mt).map ((Matrix.mulVecLin ι).restrictScalars (𝓞 K)) := hs1r
  obtain ⟨q, hq, hqr⟩ := Submodule.mem_map.mp hs1r'
  have hq' : q ∈ Mt.map ((Matrix.mulVecLin Pq).restrictScalars (𝓞 K)) := hq
  obtain ⟨z, hz, hzq⟩ := Submodule.mem_map.mp hq'
  have hvz : v.mulVec z ∈ Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat v Mt) :=
    (⟨1, Submonoid.one_mem _, by rw [one_smul]; exact Submodule.mem_map_of_mem hz⟩ :
      ∃ s ∈ w.asIdeal.primeCompl, s • (v.mulVec z) ∈ matLat v Mt)
  obtain ⟨s2, hs2, hs2v⟩ : ∃ s ∈ w.asIdeal.primeCompl, s • (v.mulVec z) ∈ Formalism.HermitianLatticesTheory.idealSmul
      (((w.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ (-δ) :
        FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Submodule (𝓞 K) K) M := hFP hvz
  have e1 : (s1 * s) • y = c⁻¹ • (v.mulVec z) := by
    have h2 : ((Matrix.mulVecLin Ψ).restrictScalars (𝓞 K)) (s1 • r) = s1 • (s • y) := by
      rw [map_smul, hry]
    rw [mul_smul, ← h2, ← hqr, ← hzq]
    change Ψ.mulVec (ι.mulVec (Pq.mulVec z)) = c⁻¹ • (v.mulVec z)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, heq]
    first
      | exact Matrix.smul_mulVec _ _ _
      | exact Matrix.smul_mulVec_assoc _ _ _
  obtain ⟨t, ht, htc⟩ := unit_at_val w c hc
  have hw0 : ((w.asIdeal : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot
  have hmem := smulK_mem_idealSmul _ _ M _ htc hs2v
  rw [← zpow_add₀ hw0, show -δ + -vw w c = -(vw w c + δ) by ring] at hmem
  refine (⟨t * s2 * (s1 * s), ?_, ?_⟩ : ∃ s ∈ w.asIdeal.primeCompl, s • y ∈ Formalism.HermitianLatticesTheory.idealSmul _ M)
  · exact mul_mem (mul_mem (Ideal.mem_primeCompl_iff.mpr ht) hs2) (mul_mem hs1 hs)
  · convert hmem using 1
    rw [mul_smul (t * s2) (s1 * s) y, e1, ← algebraMap_smul K (t * s2), ← algebraMap_smul K s2,
      smul_smul, smul_smul, map_mul]
    congr 1
    ring
end Formalism.L2.Indef.Tree
