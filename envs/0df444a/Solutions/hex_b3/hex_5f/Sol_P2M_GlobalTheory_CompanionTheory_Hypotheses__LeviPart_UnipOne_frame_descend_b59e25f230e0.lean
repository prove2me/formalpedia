-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UnipOne_frame_descend_b59e25f230e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:40:51.363719+00:00
-- url     : https://prove2.me/submissions/71d959fa-bcae-4fa8-bcbf-ec25b6a5d646

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_a6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemUnipOfArchFrame
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_ee.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdaptedBasisConjugateZeroEntries
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_90.hex_db.Thm_GlobalTheory_TauLat_map_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UnipOne
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UnipOne
theorem _root_.solution {R' : Type*} [CommRing R'] {n m : ℕ} (f : R' →+* ℂ) (hf : Function.Bijective f)
    (M : Matrix (Fin n) (Fin n) R') (X' : Matrix (Fin n) (Fin m) R') (Rw : Matrix (Fin m) (Fin n) R')
    (Pn : Fin m → Fin m → Prop) (Pr : Fin m → Prop)
    (h : ∃ N : Matrix (Fin m) (Fin m) ℂ, M.map f * X'.map f = X'.map f + X'.map f * N ∧ (∀ i j, N i j ≠ 0 → Pn i j) ∧
      ∀ v : Fin n → ℂ, (∀ i, Pr i → (Rw.map f *ᵥ v) i = 0) →
        ∃ a : Fin m → ℂ, (∀ i, a i ≠ 0 → Pr i) ∧ M.map f *ᵥ v - v = X'.map f *ᵥ a) :
    ∃ N : Matrix (Fin m) (Fin m) R', M * X' = X' + X' * N ∧ (∀ i j, N i j ≠ 0 → Pn i j) ∧
      ∀ v : Fin n → R', (∀ i, Pr i → (Rw *ᵥ v) i = 0) →
        ∃ a : Fin m → R', (∀ i, a i ≠ 0 → Pr i) ∧ M *ᵥ v - v = X' *ᵥ a := by
  obtain ⟨N, h1, h2, h3⟩ := h
  let g : ℂ → R' := Function.surjInv hf.2
  have hg : ∀ z, f (g z) = z := Function.surjInv_eq hf.2
  have hN' : (N.map g).map f = N := Matrix.ext fun i j => hg _
  refine ⟨N.map g, ?_, fun i j h => h2 i j fun h0 => h (hf.1 ?_), fun v hv => ?_⟩
  · apply Matrix.map_injective hf.1
    show (M * X').map f = (X' + X' * N.map g).map f
    rw [Matrix.map_mul, Matrix.map_add _ (map_add _), Matrix.map_mul, hN', h1]
  · show f (g (N i j)) = f 0
    rw [hg, h0, map_zero]
  · obtain ⟨a, ha, hav⟩ := h3 (f ∘ v) fun i hi => by
      rw [← RingHom.map_mulVec, hv i hi, map_zero]
    refine ⟨g ∘ a, fun i hi => ha i fun h0 => hi (hf.1 ?_), ?_⟩
    · show f (g (a i)) = f 0
      rw [hg, h0, map_zero]
    · funext i
      apply hf.1
      have e := congrFun hav i
      show f ((M *ᵥ v) i - v i) = f ((X' *ᵥ (g ∘ a)) i)
      have hfa : f ∘ g ∘ a = a := funext fun i => hg _
      rw [map_sub, RingHom.map_mulVec, RingHom.map_mulVec, hfa]
      exact e
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UnipOne
