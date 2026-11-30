-- Prove2me | solution 1 for GlobalTheory.FormalDegree.Model.ratio_chambers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:41.19587+00:00
-- url     : https://prove2.me/submissions/4016220c-97d9-4d08-b9d2-3689fb1e4ab4

import Mathlib
import Definitions.hex_f4.hex_49.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__SubmatrixMemUJsetIff_2a19d0d76c348cec
import Definitions.hex_db.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RhoCompactTwiceEqOfSignBlockOrdered
import Definitions.hex_c7.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__UnitaryOneOneChambers_bcbffca318838353
import Theorems.hex_a5.hex_4e.Thm_GlobalTheory_FormalDegree_Model_isFdeg_unique
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_51.hex_54.Thm_GlobalTheory_RealPar_isFdeg_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S MeasureTheory Matrix
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.FormalDegree GlobalTheory.FormalDegree.Model
namespace GlobalTheory.FormalDegree.Model
theorem _root_.solution (hHC : HarishChandra) {n : ℕ} {ε : Fin n → Bool} {π π' : Equiv.Perm (Fin n)}
    {lam lam' : Fin n → ℝ}
    (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hl' : Formalism.QuantumDeterminants.IsHCParam lam')
    {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {σ' : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')}
    (h : IsDS (ε ∘ π) lam (fun g => σ (g.submatrix π.symm π.symm)))
    (h' : IsDS (ε ∘ π') lam' (fun g => σ' (g.submatrix π'.symm π'.symm))) {d d' : ℝ}
    (hd : IsFdeg (Formalism.REAL.muG ε) σ d) (hd' : IsFdeg (Formalism.REAL.muG ε) σ' d') :
    d * Formalism.QuantumDeterminants.fdegHC lam' = d' * Formalism.QuantumDeterminants.fdegHC lam := by
  obtain ⟨c, -, hc⟩ := hHC n ε
  have := h.2.1
  have := h'.2.1
  rw [isFdeg_unique hd (hc π lam hl H σ h), isFdeg_unique hd' (hc π' lam' hl' H' σ' h')]
  ring
end GlobalTheory.FormalDegree.Model
