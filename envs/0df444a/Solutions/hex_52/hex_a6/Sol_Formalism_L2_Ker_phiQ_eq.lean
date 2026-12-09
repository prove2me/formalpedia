-- Prove2me | solution 1 for Formalism.L2.Ker.phiQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:38:07.47171+00:00
-- url     : https://prove2.me/submissions/61b9440d-7b7c-4491-8a84-8bd57da3c10f

import Mathlib
import Definitions.hex_f4.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_TopLawQ
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Theorems.hex_f9.hex_4a.Thm_Formalism_L2_Ker_unitV_eq
import Theorems.hex_e4.hex_04.Thm_Formalism_L2_Col_ciIntAt_div
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_cb.hex_95.Thm_Formalism_L2_Col_ciRed_of_div
import Theorems.hex_04.hex_0c.Thm_Formalism_L2_Col_redP_det
import Theorems.hex_f2.hex_13.Thm_Formalism_L2_Ker_entB_inB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
variable {P} {K : Type} [Field K]
open Classical
namespace Formalism.L2.Ker
theorem _root_.solution {q : ℕ} (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
    (k₀ r n' n : ℕ) (hn' : r ≤ n') (hn : r ≤ n) (x : HomE E (n' + 0) (n + 0)) :
    LocE.PhiQ q ξ k₀ r 0 n' 0 n x = if (∀ s l, IntAt P (x (Pi.single s 1) l)) then phiZ ξ hn hn' (redMQ P x) else 0 := by
  have hq0 := ciQ_ne_zero hu
  have hent : ∀ p p' (hp : p < n + 0) (hp' : p' < n' + 0),
      LocE.entB q k₀ 0 n' 0 n 0 0 x p p' = x (Pi.single ⟨p', hp'⟩ 1) ⟨p, hp⟩ := fun p p' hp hp' => entB_inB q k₀ n' n 0 0 x hp hp'
  unfold LocE.PhiQ
  by_cases hI : ∀ s l, IntAt P (x (Pi.single s 1) l)
  · rw [if_pos hI]
    have hC1 : ∀ p p', p < n + 0 → p' < n' + 0 → IntAt P (LocE.entB q k₀ 0 n' 0 n 0 0 x p p') := fun p p' hp hp' => by
      rw [hent p p' hp hp']
      exact hI _ _
    have hC2 : (∀ p p', r ≤ p → p < n + 0 → p' < r → IntAt P (LocE.entB q k₀ 0 n' 0 n 0 0 x p p' / (q : E))) ↔ LLz r (redMQ P x) := by
      constructor
      · intro h i j hi hj
        have h1 := h i.1 j.1 hi i.2 hj
        rw [hent _ _ i.2 j.2] at h1
        exact (ciRed_of_div hq hq0 h1).2
      · intro h p p' hp1 hp2 hp'
        have hp'' : p' < n' + 0 := lt_of_lt_of_le hp' hn'
        rw [hent p p' hp2 hp'']
        exact ciIntAt_div hq hu (hI _ _) (h ⟨p, hp2⟩ ⟨p', hp''⟩ hp1 hp')
    unfold phiZ
    by_cases hL : LLz r (redMQ P x)
    · rw [if_pos ⟨hC1, hC2.2 hL⟩, if_pos hL]
      have hmat : (Matrix.of fun s t : Fin r => LocE.entB q k₀ 0 n' 0 n 0 0 x s.1 t.1) =
          Matrix.of fun s t : Fin r => x (Pi.single (Fin.castLE hn' t) 1) (Fin.castLE hn s) := by
        ext s t
        exact hent _ _ _ _
      rw [hmat, unitV_eq, redP_det (Matrix.of fun s t : Fin r => x (Pi.single (Fin.castLE hn' t) 1) (Fin.castLE hn s)) fun s t => hI _ _]
      exact congrArg (fun N => xiZ ξ (Matrix.det N)) (Matrix.ext fun _ _ => rfl)
    · rw [if_neg (fun h => hL (hC2.1 h.2)), if_neg hL]
  · rw [if_neg hI, if_neg]
    intro h
    exact hI fun s l => by
      have h1 := h.1 l.1 s.1 l.2 s.2
      rwa [hent _ _ l.2 s.2] at h1
end Formalism.L2.Ker
