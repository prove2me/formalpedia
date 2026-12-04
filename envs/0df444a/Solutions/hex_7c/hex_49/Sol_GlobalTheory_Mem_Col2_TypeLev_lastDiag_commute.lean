-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TypeLev.lastDiag_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:08.430275+00:00
-- url     : https://prove2.me/submissions/b045b5da-a188-4479-a448-e025e2d8ebb1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_90.hex_de.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitStab
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_4b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSOfResSEqZero
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPtOfOfDecoRaw
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TypeLev
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable [StarRing E] {hc : CMData F E} [NeZero n] {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
variable {κ κ' K : Type} [Field κ] [Field κ'] [Field K] {n k rS t : ℕ} {zl : Bool}
namespace GlobalTheory.Mem.Col2.TypeLev
theorem _root_.solution {A : Type} [CommRing A] (φ : A →+* κ) (u : Aˣ) {M : GL (Fin n) κ} (hM : M ∈ JSymG κ n k rS t true) :
    Commute (bc φ (lastDiag n u)) M := by
  have h := hM.1.2.2.2 rfl
  have e : (bc φ (lastDiag n u)).1 = diagonal fun i : Fin n => φ (if i.1 + 1 = n then u.1 else 1) :=
    Matrix.diagonal_map (map_zero φ)
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Units.val_mul, Units.val_mul, e, diagonal_mul, mul_diagonal]
  by_cases hij : i = j
  · rw [hij, mul_comm]
  by_cases hi : i.1 + 1 = n
  · rw [(h j i hi).2, if_neg (Ne.symm hij), mul_zero, zero_mul]
  by_cases hj : j.1 + 1 = n
  · rw [(h i j hj).1, if_neg hij, mul_zero, zero_mul]
  · rw [if_neg hi, if_neg hj, mul_comm]
end GlobalTheory.Mem.Col2.TypeLev
