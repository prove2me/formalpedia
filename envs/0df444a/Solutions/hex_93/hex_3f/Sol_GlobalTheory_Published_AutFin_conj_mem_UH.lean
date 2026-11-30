-- Prove2me | solution 1 for GlobalTheory.Published.AutFin.conj_mem_UH
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:45:38.203135+00:00
-- url     : https://prove2.me/submissions/f7924b76-559b-4c86-85dd-4b4921a5e5c2

import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_0f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsRest
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.AutFin
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Published
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published.AutFin
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)
theorem _root_.solution {n : ℕ} {e : Fin n → Bool} {P G : Matrix (Fin n) (Fin n) ℂ} (hP : IsUnit P)
    (h : Pᴴ * Formalism.REAL.Jm e * P = G) (k : Formalism.REAL.KG e) :
    P⁻¹ * Formalism.REAL.toMK k * P ∈ Formalism.QuantumDeterminants.UH G  := by
  have hk : (Formalism.REAL.toMK k)ᴴ * Formalism.REAL.Jm e * Formalism.REAL.toMK k = Formalism.REAL.Jm e :=
    (k : Formalism.REAL.UJ e).2
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have e1 : P * (P⁻¹ * Formalism.REAL.toMK k * P) = Formalism.REAL.toMK k * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  show (P⁻¹ * Formalism.REAL.toMK k * P)ᴴ * G * (P⁻¹ * Formalism.REAL.toMK k * P) = G
  set X := P⁻¹ * Formalism.REAL.toMK k * P with hX
  calc Xᴴ * G * X = (P * X)ᴴ * Formalism.REAL.Jm e * (P * X) := by
        rw [← h, Matrix.conjTranspose_mul P X]; simp only [Matrix.mul_assoc]
    _ = Pᴴ * ((Formalism.REAL.toMK k)ᴴ * Formalism.REAL.Jm e * Formalism.REAL.toMK k) * P := by
        rw [e1, Matrix.conjTranspose_mul (Formalism.REAL.toMK k) P]; simp only [Matrix.mul_assoc]
    _ = G := by rw [hk, h]

