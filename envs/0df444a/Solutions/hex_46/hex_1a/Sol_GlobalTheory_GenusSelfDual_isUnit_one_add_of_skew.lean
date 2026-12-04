-- Prove2me | solution 1 for GlobalTheory.GenusSelfDual.isUnit_one_add_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:41:21.173951+00:00
-- url     : https://prove2.me/submissions/ea638cdc-84a2-4e49-a1d0-ec039e55f5e6

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdmissibleHarmonicLattice
import Definitions.hex_ca.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPowLeHalfPart
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_f4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsForallAbvSubLt
import Definitions.hex_65.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteNotIsUnitOneAddSmul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.GenusSelfDual
open NumberField IsDedekindDomain Polynomial
open scoped Matrix
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus IsLocalRing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)))
namespace GlobalTheory.GenusSelfDual
theorem _root_.solution (S : Matrix (Fin n) (Fin n) E) (hS : star S = -S) : IsUnit (1 + S) := by
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have h1 : (τ.mapMatrix S)ᴴ = -τ.mapMatrix S := by
    rw [← map_neg, ← hS]
    exact Matrix.ext fun i j => (IsCMField.complexEmbedding_complexConj E τ _).symm
  open scoped ComplexOrder in
  have h2 := (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self (τ.mapMatrix S))).isUnit
  have h3 : 1 + (τ.mapMatrix S)ᴴ * τ.mapMatrix S = τ.mapMatrix (1 + S) * τ.mapMatrix (1 - S) := by
    rw [h1, map_add, map_sub, map_one]; noncomm_ring
  rw [h3, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, ← RingHom.map_det] at h2
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← _root_.map_ne_zero τ]
  exact left_ne_zero_of_mul h2.ne_zero
end GlobalTheory.GenusSelfDual
