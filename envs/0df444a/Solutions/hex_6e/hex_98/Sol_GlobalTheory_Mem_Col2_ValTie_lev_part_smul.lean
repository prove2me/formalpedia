-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ValTie.lev_part_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:47:37.064825+00:00
-- url     : https://prove2.me/submissions/af79364b-22f9-4dbf-b7aa-fb702e4b103f

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_d4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianChartComplexRationalIntegralForms
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ValTie
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
open Formalism.L2.Col
variable {X : Formalism.L2.Col.Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace GlobalTheory.Mem.Col2.ValTie
theorem _root_.solution (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (s : FrmG Λ Θ) (p : DecoF X.E n ST SG Q)
    (h : FrmG.incl Λ Θ s • p = p) :
    FrmG.incl Λ Θ (1, s.2) • p = ((s.1⁻¹, 1, 1) : UF X.E n × GLG X.E n SG × GLQ X.E n Q) • p := by
  have e : FrmG.incl Λ Θ (1, s.2) = ((s.1⁻¹, 1, 1) : UF X.E n × GLG X.E n SG × GLQ X.E n Q) * FrmG.incl Λ Θ s :=
    Prod.ext (inv_mul_cancel s.1).symm (one_mul _).symm
  rw [e, mul_smul, h]
end GlobalTheory.Mem.Col2.ValTie
