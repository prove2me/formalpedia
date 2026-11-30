-- Prove2me | solution 1 for GlobalTheory.ConsExists.exists_choice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:46:18.837648+00:00
-- url     : https://prove2.me/submissions/2c96f9a7-d895-4d00-9c80-97a3e417b7d6

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialsSpan
import Definitions.hex_76.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducibleStatement
import Definitions.hex_76.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfResidueSpanEqTopStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrthogonalIdempotentsHeckeSpanRepStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemHeckeAlgebraStatement
import Definitions.hex_51.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDetMemHeckeAlgebraOfHeckeSpanStatement
import Definitions.hex_c0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetPencilMemHeckeAlgebraStatement
import Definitions.hex_9d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentRankConstOfCharpolyInLocalFunctionsStatement
import Definitions.hex_bf.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImageStatement
import Definitions.hex_c2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeSpanCorrectionDistinctEigenvaluesStatement
import Definitions.hex_dd.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankIdempotentBlockCharPolyOfProjectionStatement
import Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankEqOfActsThroughFirstBlockStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRankMapFieldStatement
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChangeStatement
import Definitions.hex_57.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveRootsOfNcardRootSetStatement
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamilyStatement
import Definitions.hex_b2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockRootFactorsRankOneDomainStatement
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOtherRootFactorsActionFirstCoordinateStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjOnCharValuesAndLengthQuotientStatement
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlockActionStatement
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_72.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMapRepEqTop
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Theorems.hex_82.hex_c8.Thm_GlobalTheory_ConsExists_charZero_of_finite
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_ConsExists_blockPol_map
import Theorems.hex_32.hex_cd.Thm_GlobalTheory_ConsExists_rank_const
import Theorems.hex_86.hex_04.Thm_GlobalTheory_ConsExists_corner_act
import Theorems.hex_87.hex_f0.Thm_GlobalTheory_ConsExists_span_top
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_ec.hex_44.Thm_GlobalTheory_IdemConstRank_rank_const
import Theorems.hex_8a.hex_ed.Thm_GlobalTheory_RootFactor_blockPol_map
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_T_exists_heckeSpan_correction_distinct_eigenvalues
import Theorems.hex_53.hex_d7.Thm_GlobalTheory_T_exists_orthogonal_idempotents_heckeSpan_rep
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_T_rank_idempotentBlockCharPoly_of_projection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConsExists
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
variable {Γ X A : Type} [Group Γ] [CommRing A] {n r t : ℕ}
namespace GlobalTheory.ConsExists
theorem _root_.solution (l : ℕ) [Fact l.Prime] [Finite X] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℤ_[l] A] [Module.Finite ℤ_[l] A] {T : Subalgebra A (X → A)} {Z : Finset X}
    {rep : X → (Γ →* GL (Fin n) A)} {ρ : X → (Γ →* GL (Fin r) A)} {χ : ℕ → (Γ →* Aˣ)}
    (hr : 2 ≤ r) (hS : HidaSetting t T Z rep ρ χ) {π : X} (hπ : π ∈ Z) (g0 : Γ)
    (hinj : Function.Injective fun c : Fin t => ((χ ((c : ℕ) + 1) g0 : Aˣ) : A)) (L : ℕ) :
    ∃ eB e1 X0, IsChoice t T rep ρ χ π g0 L eB e1 X0 := by
  haveI := charZero_of_finite l A
  obtain ⟨hl, hsep, -, hT, hirr, -, hdec, habs⟩ := hS
  obtain ⟨e, hd⟩ := hdec π hπ
  obtain ⟨eB, e1, hid, heB, he1⟩ := GlobalTheory.T.exists_orthogonal_idempotents_heckeSpan_rep l T rep (ρ π) χ π e hr (span_top (habs π hπ)) hd
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hat := GlobalTheory.T.rank_idempotentBlockCharPoly_of_projection e _ _ _ heB (corner_act e heB (hd g0))
  obtain ⟨s, hs, hroots⟩ := GlobalTheory.T.exists_heckeSpan_correction_distinct_eigenvalues (t := t) T rep π g0 eB (ϖ ^ L) (pow_ne_zero _ hϖ.ne_zero) hsep hirr
    hid.1 hid.2.2.1 (fun x => by rw [rank_const hl hT hid.1 hid.2.2.1 x π]; exact hat.1) (by
      rw [blockPol_map, Matrix.map_mul, Matrix.map_mul]
      refine hat.2 ▸ Polynomial.separable_prod_X_sub_C_iff.2 ?_
      exact (IsFractionRing.injective A (FractionRing A)).comp hinj)
  exact ⟨eB, e1, _, hid, ⟨e, hd, heB, he1⟩, ⟨ϖ, s, hϖ, hs, rfl⟩, hroots⟩
end GlobalTheory.ConsExists
