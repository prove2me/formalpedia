-- Prove2me | solution 1 for GlobalTheory.PZ.PeriodVector.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:50.844954+00:00
-- url     : https://prove2.me/submissions/b6de865b-7aa7-4ed7-9855-d4719226207b

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_a8.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEmbOfFixed
import Definitions.hex_9f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrobeniusPeriodRingInjective
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_fb.hex_d5.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisIncl
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_PZ_PeriodVector_iterate_finrank
import Theorems.hex_e8.hex_1c.Thm_GlobalTheory_PZ_PeriodVector_exists_lift
import Theorems.hex_5c.hex_6c.Thm_GlobalTheory_PZ_PeriodVector_exists_unram
import Theorems.hex_0e.hex_2a.Thm_GlobalTheory_PZ_PeriodVector_exists_dcris
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_93.hex_85.Thm_GlobalTheory_AcrisK_Ev_frob
import Theorems.hex_e4.hex_bd.Thm_GlobalTheory_AcrisK_frobB_inK
import Theorems.hex_e6.hex_24.Thm_GlobalTheory_AcrisK_frobB_toB
import Theorems.hex_35.hex_d6.Thm_GlobalTheory_AcrisK_frobC_inC
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_AcrisK_galB_inK
import Theorems.hex_0b.hex_65.Thm_GlobalTheory_AcrisK_galB_toB
import Theorems.hex_78.hex_56.Thm_GlobalTheory_AcrisK_galC_inC
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_HWL_Letters_sigma_fixed
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_00.hex_47.Thm_GlobalTheory_MemLoc_CrisMap_exists_lift
import Theorems.hex_a6.hex_a1.Thm_GlobalTheory_MemLoc_PhiInj_algebraMap_acris_bcris_injective
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_MemLoc_SecEx_exists_lift
import Theorems.hex_db.hex_fc.Thm_GlobalTheory_RingIface_aB_eq_alg
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_UnramIdem_exists_lift
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open GlobalTheory.BKReal GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PZ GlobalTheory.PZ.PeriodVector
namespace GlobalTheory.PZ.PeriodVector
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P), Nonempty (LocTied l P AI) →
    ∀ (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ) (π : ↥(OL K)) (t : BK K), t ≠ 0 → frobB K t = inK K (π : ↥K.1) * t →
      (∀ g : ↥(GK K), galB g t = inK K (χ g : ↥K.1) * t) →
      ∃ e ∈ Dcris (P.PD K) (lineRep (K := K) (LL := K) χ⁻¹),
        (φVB (P.PD K) (LL := ↥K.1) (V := Fin 1 → ↥K.1) ^ Module.finrank ℚ_[l] ↥(K0 K)) e = ((π : ↥K.1)) • e ∧
        Module.finrank ↥K.1 ↥(Submodule.span ↥K.1 (Set.range fun c : ↥(K0 K) =>
            mulVB (Qp := ℚ_[l]) (K₀ := ↥(K0 K)) (B := P.R.B) (LL := ↥K.1) (V := Fin 1 → ↥K.1) c e)) =
          Module.finrank ℚ_[l] ↥(K0 K) := by
  intro l _ P AI ⟨T⟩ K χ π t ht hφ hg
  haveI := (P.PD K).finK₀
  choose κ hκ hκ' using exists_unram T K
  let u : Per.Acris l →+* P.R.B := T.eB.symm.toRingHom.comp (algebraMap (Per.Acris l) (Per.Bcris l))
  have hu : ∀ a, T.eB (u a) = algebraMap (Per.Acris l) (Per.Bcris l) a := fun a => T.eB.apply_symm_apply _
  obtain ⟨v, hv0, hvc, hv⟩ := exists_lift K u
    (T.eB.symm.injective.comp (PhiInj.algebraMap_acris_bcris_injective l)) κ hκ
    (fun w => T.eB.injective ((hκ' w).trans ((GlobalTheory.RingIface.aB_eq_alg l _).trans (hu _).symm))) t ht
  have hfix := GlobalTheory.HWL.Letters.sigma_fixed P K
  have hφn : ∀ (n : ℕ) (a : Per.Acris l), ((P.PD K).φ ^ n) (u a) = u ((⇑(phiA l))^[n] a) := fun n a => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', AlgHom.mul_apply, ih, Function.iterate_succ_apply']
      refine T.eB.injective ?_
      rw [P.PD_φ, T.frob, hu, hu]
      exact (ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.2 _
  have hσn : ∀ (n : ℕ) (c : ↥(K0 K)), ((P.PD K).φ ^ n) (algebraMap ↥(K0 K) P.R.B c) =
      algebraMap ↥(K0 K) P.R.B (((P.PD K).σ ^ n) c) := fun n c => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, (P.PD K).φ_K₀, pow_succ', AlgHom.mul_apply]
  have h1 := hv ((P.PD K).φ ^ Module.finrank ℚ_[l] ↥(K0 K)) _ (frobB K) _
    (fun c => by rw [hσn, iterate_finrank _ (P.PD K).σ_bij hfix]) (hφn _)
    (fun a => by rw [frobB_toB, frobC_inC]; rfl) frobB_inK hφ
  have h2 := fun g : ↥(GK K) => hv (((P.PD K).actB g).toAlgHom.restrictScalars ℚ_[l]) (sigA (g : GQ l)) (galB g) _
    (fun c => ((P.PD K).actB g).commutes c) (fun a => T.eB.injective (by
      change T.eB ((P.PD K).actB g (u a)) = _
      rw [P.PD_actB, T.actB, hu, hu]
      exact (ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.1 (g : GQ l) a))
    (fun a => by rw [galB_toB, galC_inC]) (galB_inK g) (hg g)
  exact exists_dcris (P.PD K) hfix χ _ (fun _ => rfl) _ v hv0 hvc h1 h2
end GlobalTheory.PZ.PeriodVector
