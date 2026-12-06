-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelFrame.StdCompact.unit_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:32.232114+00:00
-- url     : https://prove2.me/submissions/cd810755-fa69-4744-9ef9-cbe78cb61fe6

import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardCompactFrameEquiv
import Theorems.hex_cf.hex_57.Thm_GlobalTheory_CompanionTheory_SiegelFrame_StdCompact_conj_unit_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrame GlobalTheory.CompanionTheory.SiegelFrame.StdCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace GlobalTheory.CompanionTheory.SiegelFrame.StdCompact
theorem _root_.solution (hI : DictInf) (hcm : IsCMExt F E σ) (χ : Chr F E) (B : Base F E)
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) :
    (∀ w, M.map (piInf (B.emb w)) * (M.map (piInf (B.emb w)))ᴴ = 1) ↔
      ∀ w, M.map ((adCM σ χ).φ w) ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ := by
  have key : ∀ (τ : AE F E →+* ℂ) (w' : InfinitePlace E),
      ((∀ z, τ z = (adStd E).φ w' (eqv F E z)) ∨ ∀ z, τ z = starRingEnd ℂ ((adStd E).φ w' (eqv F E z))) →
      (M.map τ * (M.map τ)ᴴ = 1 ↔ M.map ((adCM σ χ).φ w') ∈ Matrix.unitaryGroup (Fin n ⊕ Fin n) ℂ) := by
    intro τ w' h
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    rcases h with h | h
    · have e : M.map τ = M.map ((adCM σ χ).φ w') := by
        ext i j
        exact h _
      rw [e]
    · have e : M.map τ = (M.map ((adCM σ χ).φ w')).map (starRingEnd ℂ) := by
        ext i j
        exact h _
      rw [e]
      exact conj_unit_iff _
  obtain ⟨h1, h2⟩ := (hI F E σ hcm).2 B.emb
  constructor
  · intro h w'
    obtain ⟨w, hw⟩ := h2 w'
    exact (key _ w' hw).1 (h w)
  · intro h w
    obtain ⟨w', hw⟩ := h1 w
    exact (key _ w' hw).2 (h w')
end GlobalTheory.CompanionTheory.SiegelFrame.StdCompact
