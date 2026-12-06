-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.HT.TwDer.der_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:39:57.581727+00:00
-- url     : https://prove2.me/submissions/ac993fb1-3004-44e0-874b-96469b18c6a5

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_be.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RelOfTorsion
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_c8.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderEmbeddingOpenCoverStatement
import Definitions.hex_0d.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianAdicTorsionOneStatement
import Definitions.hex_ef.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumber
import Definitions.hex_aa.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianAdicTorsionThree
import Theorems.hex_3a.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_HT_TwDer_der_all
import Theorems.hex_0a.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Ar_HT_TwDer_finite_levGrp__059f999d2a4b
import Theorems.hex_56.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_HT_TwDer_valuationRing_of_integers
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_e9.hex_61.Thm_GlobalTheory_T_btOrder_embedding_open_cover
import Theorems.hex_a9.hex_0c.Thm_GlobalTheory_T_existsUnique_btOrder_embedding
import Theorems.hex_49.hex_da.Thm_GlobalTheory_T_lie_model_finite_base_change
import Theorems.hex_78.hex_90.Thm_GlobalTheory_T_semiabelian_adic_torsion_one
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.HT.TwDer
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.CompanionTheory.Ar.HT.TwDer
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [IsDomain O] [Algebra O C] (hv : v.Integers O) (hp : v (p : C) < 1) (hO : IsAdicComplete (Ideal.span {(p : O)}) O) (S : Scheme.{0}) [IsLocallyNoetherian S] (G : Over S) [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) (y : Spec (CommRingCat.of O) ⟶ S) (La : Type) [AddCommGroup La] [Module.Free ℤ La] [Module.Finite ℤ La] (X : TorsTower p G y La) (L : Type) [AddCommGroup L] [Module O L] (M : LieModel G y L) (n : ℕ), (∀ f ∈ (X.Γ n).btOrder ⊤, ∃ w, X.IsDer M n f w) ∧ (∀ f w w', X.IsDer M n f w → (X.IsDer M n f w' ↔ ∃ u : Module.Dual O L, w' = w + (p ^ n) • u)) ∧ (∀ w, ∃ f ∈ (X.Γ n).btOrder ⊤, X.IsDer M n f w) ∧ (∀ f g w w', X.IsDer M n f w → X.IsDer M n g w' → X.IsDer M n (f + g) (w + w') ∧ X.IsDer M n (f * g) (f 1 • w' + g 1 • w)) ∧ (∀ r : O, X.IsDer M n (fun _ => r) 0) ∧ ∀ f : augIdeal ((X.Γ n).btOrder ⊤), X.IsDer M n f.1.1 0 → (f : (X.Γ n).btOrder ⊤) ∈ augIdeal ((X.Γ n).btOrder ⊤) ^ 2 := by
  intro p _ C _ _ _ v O _ _ _ hv hp hO S _ G _ _ hG y La _ _ _ X L _ _ M n
  haveI : ValuationRing O := valuationRing_of_integers v hv
  haveI : IsLocalRing O := inferInstance
  haveI : IsIntegrallyClosed O := inferInstance
  haveI : Smooth G.hom := hG.smooth
  haveI : Finite (LevGrp La p n) := finite_levGrp' (Fact.out) n
  haveI : Module.Projective O L := (GlobalTheory.T.lie_model_finite_base_change S G O y L M).2.1
  obtain ⟨U, H, hfin, -⟩ := GlobalTheory.T.semiabelian_adic_torsion_one p C v O hv hp hO S G hG y La X
  obtain ⟨j, hj, -⟩ := GlobalTheory.T.existsUnique_btOrder_embedding O _ (X.Γ n)
  haveI := (GlobalTheory.T.btOrder_embedding_open_cover O _ (X.Γ n) (U n) (hfin n) j hj).1
  exact der_all (X.Γ n) (X.tors n) M hj (U n) (hfin n).one
end GlobalTheory.CompanionTheory.Ar.HT.TwDer
