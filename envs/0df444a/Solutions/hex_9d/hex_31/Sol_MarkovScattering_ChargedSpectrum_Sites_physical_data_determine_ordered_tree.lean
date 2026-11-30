-- Prove2me | solution 1 for MarkovScattering.ChargedSpectrum.Sites.physical_data_determine_ordered_tree
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:56:46.935529+00:00
-- url     : https://prove2.me/submissions/7f4914f4-16f3-41f9-a430-78fc3cd314b5

import Definitions.hex_56.hex_4c.Def_MarkovScatteringCharged_ChargedSpectrumClosure

open MarkovScattering MarkovScattering.WordPlanarTrees MarkovScattering.ChargedSpectrum.Sites Matrix
noncomputable section
variable {A : Type*} [Fintype A] [DecidableEq A]
variable {P Q : Matrix A A ℂ}

theorem solution (F : Frame P) (H : Frame Q)
    (offset scale : ℝ) (hpos : ∀ a, 0 ≤ F.mass offset scale a)
    (mass : F.mass offset scale = H.mass offset scale)
    (readings : F.physicalRead offset scale = H.physicalRead offset scale)
    {m : ℕ} (X : Finset (Fin m) → ℝ) (external : ℕ → A → ℂ)
    (tree : Tree m) (i : ℕ) (a : A) :
    SpeciesTree.diagramCurrent
        (F.speciesData offset scale X (fun j => F.synth *ᵥ external j)) tree i a =
      SpeciesTree.diagramCurrent
        (H.speciesData offset scale X (fun j => H.synth *ᵥ external j)) tree i a := by
  let s := commonPhysicalEnergy (F.mass offset scale) offset
  let probe := physicalProbeDatum s
  have nonzero (b c : A) : probeWeight (F.mass offset scale) probe b c ≠ 0 :=
    physicalProbeWeight_ne_zero _ _ _ _ (commonPhysicalEnergy_pos _ _)
      (mass_le_commonPhysicalEnergy _ _ _) (mass_le_commonPhysicalEnergy _ _ _) (hpos c)
  have readF (a b c : A) :
      F.physicalRead offset scale a b c =
        SpeciesTree.observe (F.speciesData offset scale probe (F.neutralPreparation b c))
          Finset.univ 0 a := rfl
  have readH (a b c : A) :
      F.physicalRead offset scale a b c =
        SpeciesTree.observe (H.speciesData offset scale probe (H.neutralPreparation b c))
          Finset.univ 0 a := by
    have h := congrFun (congrFun (congrFun readings a) b) c
    simpa only [Frame.physicalRead, ← mass, probe, s] using h
  have reconstructedF :=
    dataFromNeutralProbe_eq F offset scale probe _ readF nonzero X external
  have reconstructedH :=
    dataFromNeutralProbe_eq H offset scale probe _ readH
      (by simpa only [← mass] using nonzero) X external
  rw [← mass, reconstructedF] at reconstructedH
  rw [reconstructedH]
