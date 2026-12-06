-- Prove2me | solution 1 for GlobalTheory.ExpFrame.Tests.galSide_invFrame
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:12:23.570958+00:00
-- url     : https://prove2.me/submissions/f282214e-5732-49cf-8d5d-cb0f2be3dd84

import Mathlib
import Definitions.hex_65.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwoClassFrameHasLevelSetting
import Definitions.hex_74.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockPairCycPow
import Definitions.hex_d1.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDataOfCongruentHeckeSystem
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_fc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseRangeOfIsAlgClosed
import Definitions.hex_c2.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HeightTrivialParameterEqZero
import Theorems.hex_03.hex_2f.Thm_GlobalTheory_ExpFrame_Inhab_allPlaces_reads
import Theorems.hex_dd.hex_25.Thm_GlobalTheory_ExpFrame_Inhab_crysWith_cyc_pow
import Theorems.hex_38.hex_bf.Thm_GlobalTheory_ExpFrame_Tests_eq_of_invFrame_isEig
import Theorems.hex_fb.hex_30.Thm_GlobalTheory_ExpFrame_Tests_height_trivialParameter_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.Published.CharAboveModel
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds Formalism.CohomologicalDescent.LD
open GlobalTheory GlobalTheory.ExpFrame GlobalTheory.ExpFrame.Tests
variable (l : ℕ) [Fact l.Prime]
variable {E Ω : Type} [Field E] [NumberField E] [IsCMField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
theorem solution (inc : Unit → (E →+* Qbar l)) (W : Wts Unit) (hj : W.j () = 0) :
    GalSide Ω inc parOne W (invFrame l) fun _ => True := by
  have hcp : ∀ σ : G E Ω, ((rk1 (cyc E Ω l ^ 0) σ).val).charpoly = Polynomial.X - Polynomial.C 1 := fun σ => by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp [rk1]
  have hR : (Inhab.allPlaces l E Ω).Reads 1 (sysOf (I := Unit) 1 (fun _ _ => ()) (fun _ => 1)) fun _ => Polynomial.X - Polynomial.C 1 := by
    have : sysOf (l := l) (Pl := HeightOneSpectrum (𝓞 E)) (I := Unit) 1 (fun _ _ => ()) (fun _ => 1) = fun _ _ => 1 := by
      funext P k; simp [sysOf]
    rw [this]
    exact Inhab.allPlaces_reads l E Ω
  refine ⟨_, fun _ _ => (), Inhab.allPlaces l E Ω, id, Or.inl rfl, fun mu θ _ h => ?_, fun θ h _ => ?_⟩
  · obtain ⟨hm, rfl⟩ := eq_of_invFrame_isEig l h
    refine ⟨rk1 (cyc E Ω l ^ 0), fun _ _ => 0, fun τ a => ?_, ?_, ?_⟩
    · have ha : ∀ b : Fin parOne.Nr, (b : ℕ) = 0 := fun b => Nat.lt_one_iff.1 b.2
      rw [height_trivialParameter_eq_zero, ha, ha]
      simp [Formalism.CohomologicalDescent.UnitNormBounds.UN, parOne, hm]
    · exact Inhab.crysWith_cyc_pow E Ω l 0
    · have : (fun σ : G E Ω => ((rk1 (cyc E Ω l ^ 0) σ).val).charpoly) = fun _ => Polynomial.X - Polynomial.C 1 := funext hcp
      exact this ▸ hR
  · obtain ⟨hm, rfl⟩ := eq_of_invFrame_isEig l h
    refine ⟨0, 1, fun _ => cyc E Ω l ^ 0, fun _ => 0, rfl, continuous_const, fun s => ?_, fun τ => ?_, ?_⟩
    · have hs : (s : ℕ) = 0 := Nat.lt_one_iff.1 s.2
      rw [hs]
      exact Inhab.crysWith_cyc_pow E Ω l 0
    · rw [height_trivialParameter_eq_zero]
      simp [Wts.bot, Wts.U, kc, Formalism.CohomologicalDescent.UnitNormBounds.UN, parOne, hm, hj]
    · have : (fun σ : G E Ω => ((1 : G E Ω →* GL (Fin 0) (Qbar l)) σ).val.charpoly *
          ∏ s : Fin 1, (Polynomial.X - Polynomial.C (((cyc E Ω l ^ 0) σ : (Qbar l)ˣ) : Qbar l))) =
          fun _ => Polynomial.X - Polynomial.C 1 := by
        funext σ
        simp [Matrix.charpoly]
      exact this ▸ hR
