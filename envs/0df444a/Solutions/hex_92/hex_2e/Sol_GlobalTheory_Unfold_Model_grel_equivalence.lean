-- Prove2me | solution 1 for GlobalTheory.Unfold.Model.grel_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:54.535426+00:00
-- url     : https://prove2.me/submissions/4a696908-7c62-4c12-b33c-a1898110e357

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_Unfold_Model_ext_unitary
import Theorems.hex_30.hex_b6.Thm_GlobalTheory_Unfold_Model_grel_symm
import Theorems.hex_89.hex_7c.Thm_GlobalTheory_Unfold_Model_one_mem_stabY
import Theorems.hex_51.hex_da.Thm_GlobalTheory_Unfold_Model_perp_of_fix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Z : LocDat D} {FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS} {Tn T'n : ℕ}
  {F : LFlag (VS D) D.R.rS (Tn : D.host.E)} {F' : LFlag (VS D) D.R.rS (T'n : D.host.E)}
theorem solution (hB : Based Z FP Tn T'n F F') : Equivalence (GRel (Z := Z) (FP := FP) F F') := by
  refine ⟨fun y => ⟨1, one_mem_stabY F F' y⟩, grel_symm F F', ?_⟩
  rintro y₁ y₂ y₃ ⟨h, hh, hm⟩ ⟨k, hk, km⟩
  refine ⟨k * h, (StabilizingSubgroup F F').mul_mem hk hh, fun p => ?_⟩
  obtain ⟨g, hg, m1, m2, m3⟩ := hm p
  obtain ⟨g', hg', n1, n2, n3⟩ := km p
  have hu : LocNG.IsUnitary (locH Z p) g := ext_unitary hh.1 hg
  have hA : ∀ a, g ((FP p).A.f a) = (FP p).A.f a := fun a => by
    rw [(hB p).1]; simp only [map_smul]; rw [hg, hh.2.1]
  have hB' : ∀ a, g ((FP p).B.f a) = (FP p).B.f a := fun a => by
    rw [(hB p).2.1]; simp only [map_smul]; rw [hg, hh.2.2]
  refine ⟨g' * g, fun x => ?_, fun x y e => ?_, fun x y e => ?_, fun x' y' x y e' e => ?_⟩
  · show g' (g _) = baseChange₂ D p (k (h x)); rw [hg, hg']
  · exact (m1 x ⟨g x, perp_of_fix _ g hu hA x x.2⟩ rfl).trans (n1 _ y e)
  · exact (m2 x ⟨g x, perp_of_fix _ g hu hB' x x.2⟩ rfl).trans (n2 _ y e)
  · exact (m3 x' ⟨g x', perp_of_fix _ g hu hB' x' x'.2⟩ x ⟨g x, perp_of_fix _ g hu hA x x.2⟩ rfl rfl).trans
      (n3 _ y' _ y e' e)
