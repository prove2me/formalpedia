-- Prove2me | solution 1 for MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_model
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:57:06.41978+00:00
-- url     : https://prove2.me/submissions/02dd99f8-b6bc-4697-a3d1-b6a55ff08203

import Definitions.hex_56.hex_4c.Def_MarkovScatteringCharged_ChargedSpectrumClosure

open MarkovScattering MarkovScattering.ChargedSpectrum.Sites
open MarkovScattering.ChargedSpectrum.Perturbation
open Matrix
noncomputable section
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {P Q : Matrix A A ℂ}

theorem solution (F : Frame P) (H : Frame Q) (offset scale : ℝ)
    (hmid : 0 ≤ offset) (hs : 0 < scale) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale) (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    (π ρ : A → ℝ) (hF : ∀ a x, F.analyze a x = star (F.synth x a)*(π x : ℂ))
    (hH : ∀ a x, H.analyze a x = star (H.synth x a)*(ρ x : ℂ)) :
    let μ := F.mass offset scale
    let s := commonPhysicalEnergy μ offset
    (∀ a b c, PhysicalProbe (μ b) offset (μ c) (μ a) s (-s/2)) ∧
      ∃ E : A ≃ A, (∀ x y, Q x y = P (E x) (E y)) ∧ (∀ x, ρ x = π (E x)) ∧
        ∀ (n v : ℕ) (T : Matrix B B ℂ) (source : Fin n → B → A → ℂ),
          coefficient n v T Q ρ offset scale (H.siteSource source) =
          coefficient n v T P π offset scale (F.siteSource source) := by
  let X := physicalProbeDatum (commonPhysicalEnergy (F.mass offset scale) offset)
  have reg (b c : A) : probeWeight (F.mass offset scale) X b c ≠ 0 :=
    physicalProbeWeight_ne_zero _ _ _ _ (commonPhysicalEnergy_pos _ _)
      (mass_le_commonPhysicalEnergy _ _ _) (mass_le_commonPhysicalEnergy _ _ _) (hpos c)
  have eqRead (a b c : A) : SpeciesTree.observe (F.speciesData offset scale X (F.neutralPreparation b c)) Finset.univ 0 a =
      SpeciesTree.observe (H.speciesData offset scale X (H.neutralPreparation b c)) Finset.univ 0 a := by
    have h := congrFun (congrFun (congrFun readings a) b) c
    simpa only [Frame.physicalRead,← mass,X] using h
  obtain ⟨E,hk,hw,hmode⟩ := walk_from_neutral_probes F H hs.ne' mass X reg eqRead π ρ hF hH
  refine ⟨fun a b c => (F.physical_neutral_probe offset scale hmid hpos a b c).1,E,hk,hw,?_⟩
  intro n v T source
  have hsrc : H.siteSource source = fun i (x : B × A) => F.siteSource source i (x.1,E x.2) := by
    funext i x
    simp only [Frame.siteSource,mulVec,dotProduct,hmode]
  rw [hsrc,all_orders_relabel n v T E hk hw]
