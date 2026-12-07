-- Prove2me | solution 1 for GlobalTheory.ConjMark.marking_of_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T01:41:35.415676+00:00
-- url     : https://prove2.me/submissions/be4b01f9-ccff-445d-bc24-853197486932

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_ea.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingConj
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsSplitPeriod
import Definitions.hex_07.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDatumRankOne
import Definitions.hex_f2.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RationalPointsAdelicUnitaryEqUnitaryStatement
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletionStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeRationalTranslateInvarianceStatement
import Definitions.hex_27.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompatStatement
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryMatrixOfLatticeIsometry
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingThird
import Definitions.hex_61.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqSmulOfFinrankOne
import Definitions.hex_9f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MarkingConjugateComponentAdelic
import Theorems.hex_96.hex_cc.Thm_GlobalTheory_CM_LatData_finrank_lat
import Theorems.hex_10.hex_79.Thm_GlobalTheory_CompRat_exists_isSplit_period
import Theorems.hex_57.hex_52.Thm_GlobalTheory_CompRat_marking_conj
import Theorems.hex_f4.hex_c5.Thm_GlobalTheory_ConjMark_exists_matrix_split
import Theorems.hex_6d.hex_ac.Thm_GlobalTheory_ConjMark_exists_of_matched
import Theorems.hex_26.hex_1d.Thm_GlobalTheory_IsoExt_exists_unitary_of_isometry
import Theorems.hex_3a.hex_ca.Thm_GlobalTheory_RankOneDatum_exists_datum_rank_one
import Theorems.hex_c0.hex_30.Thm_GlobalTheory_T_rational_points_adelicUnitary_eq_unitary
import Theorems.hex_b0.hex_eb.Thm_GlobalTheory_T_relabelEmbeddings_good_bijective_conj_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.Member
open scoped TensorProduct Matrix nonZeroDivisors
open GlobalTheory.CompRat
open GlobalTheory GlobalTheory.ConjMark
set_option maxHeartbeats 2000000
theorem solution : ∀ (D : D7) (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (σ : c.F →+* ℂ) (V : HSp D) (r : ℕ) (C : Ctx Xo c σ V r), C.OK → (Dw.p = 0 ∨ Dw.q = 0 ∨ 3 ≤ Dw.p + Dw.q) → ∀ τ : ℂ ≃+* ℂ, τ H.rt0 = H.rt0 → ∀ (Cv : Curve H) (io : Cv.P.A.left ⟶ Cv.P.A.left) (s : ℤ × ℤ) (π : Fin C.F.n → Fin C.F.n), Cv.ActsBy τ io l.M s → ConjugationPermutesPeriods C.F τ π → ∀ h γ k h' γ', C.Mark h k γ → C.Mark h' (π k) γ' → ∃ δ ∈ GQ V, ∃ u : GA D V, gLat V u = latHat V ∧ finHom V (γ' * h') * finHom V u = finHom V δ * finHom V (γ * h) ∧ ((Matrix.GeneralLinearGroup.det (finHom V (u)) : (Af D.host.F ⊗[D.host.F] D.host.E)ˣ) : (Af D.host.F ⊗[D.host.F] D.host.E)) * ((1 : Af D.host.F) ⊗ₜ[D.host.F] ((wE H s ^ Dw.p * H.bar (wE H s) ^ Dw.q : 𝓞 D.host.E) : D.host.E)) - 1 ∈ GlobalTheory.AdLat.hat1 D.host.F ((algebraMap (𝓞 D.host.E) D.host.E) '' (l.Mb : Set (𝓞 D.host.E))) := by
  intro D H Dw l Xo c σ V r C hC hsig τ hτ Cv io s π hact hπ h γ k h' γ' hm hm'
  obtain rfl : V.rank = r := C.hr
  have hty := (GlobalTheory.T.relabelEmbeddings_good_bijective_conj_compat _ H l c σ hC.good).2.2.2 Dw C.g C.e
  obtain ⟨P, hP, hsplit⟩ := GlobalTheory.CompRat.exists_isSplit_period _ H Dw l Xo _ C.g _ C.F hC.pos hC.good hty hC.lA
    (hsig.imp_right (Or.imp_right fun h3 => ⟨h3, GlobalTheory.RankOneDatum.exists_datum_rank_one D H Dw V C.ι hC.iota hC.pos⟩)) k
  obtain ⟨P', hP', hu⟩ := hπ k P hP
  obtain ⟨Φ, hiso, -, -, hΦ⟩ := GlobalTheory.CompRat.marking_conj _ H Dw l Xo _ C.g _ C.F hC.pos hC.good hty hC.lA τ hτ Cv io hact.1
    k P hP (π k) P' hP' hsplit hu s hact
  have hG : ∀ k, (C.M.X k).Gm = -V.gramᵀ := fun k => (hC.modelW k).1
  let φ : ∀ k, (C.F.Di k).La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E) := fun k =>
    (C.M.X k).Λ.subtype ∘ₗ (C.M.φ k).toLinearMap
  have hr : ∀ k, Set.range (φ k) = (C.M.X k).Λ := fun k => by
    ext v
    exact ⟨by rintro ⟨a, rfl⟩; exact (C.M.φ k a).2, fun hv => ⟨(C.M.φ k).symm ⟨v, hv⟩,
      congrArg Subtype.val ((C.M.φ k).apply_symm_apply ⟨v, hv⟩)⟩⟩
  have hmod : ∀ k, Function.Injective (φ k) ∧ Submodule.span D.host.E (Set.range (φ k)) = ⊤ ∧
      (∀ a b, cc ((-V.gramᵀ) a b) = (-V.gramᵀ) b a) ∧ (-V.gramᵀ).det ≠ 0 ∧
      ∀ x y, (((C.F.Di k).EF x y : ℤ) : ℚ) =
        Algebra.trace ℚ D.host.E (-(-D.host.xi0) * herm (-V.gramᵀ) (φ k x) (φ k y)) := fun k =>
    ⟨Subtype.val_injective.comp (C.M.φ k).injective, by rw [hr]; exact (C.M.X k).Λ_span,
      hG k ▸ (C.M.X k).Gm_herm, hG k ▸ (C.M.X k).Gm_det, fun x y => by
        rw [← (hC.modelW k).2, ← hG k]; exact hC.base.ef k x y⟩
  obtain ⟨δ', hδ1, hδ2⟩ := GlobalTheory.IsoExt.exists_unitary_of_isometry _ H _ _ _ (-(-D.host.xi0)) (-V.gramᵀ) (φ k) (φ (π k)) Φ
    (by
      have := (C.M.X k).ξ0_im
      rw [(hC.modelW k).2] at this
      simp only [cc, map_neg] at this ⊢
      rw [this]) (hmod k) (hmod (π k)) hiso
  obtain ⟨r1, -, r3, -⟩ := GlobalTheory.T.rational_points_adelicUnitary_eq_unitary D V
  obtain ⟨δ, hδ⟩ := r3 δ' hδ1
  have := (C.F.Di k).fin
  obtain ⟨hp, hq⟩ := GlobalTheory.CM.LatData.finrank_lat hP (by rw [(C.F.sig k).1, (C.F.sig k).2]; exact hty) one_pos
    (fun a => by rw [show _ ⊔ _ = ⊤ from hsplit]; trivial)
  obtain ⟨S, hdet, hSp, hSm⟩ := exists_matrix_split hC.base.rank (φ k) (hmod k).2.1 _ _ hsplit
    (hp.trans (C.F.sig k).1) (hq.trans (C.F.sig k).2) (wE H s : D.host.E) (H.bar (wE H s) : D.host.E)
  have hS : ∀ a ∈ GlobalTheory.PureType.lat hP H.rt0, ∀ b ∈ GlobalTheory.PureType.lat hP (-H.rt0),
      S *ᵥ φ k (a + b) = φ k (wE H s • a + H.bar (wE H s) • b) := fun a ha b hb => by
    rw [map_add, Matrix.mulVec_add, hSp a ha, hSm b hb, map_add, map_smul, map_smul]
    rfl
  have hdec : ∀ v : (C.F.Di k).La, ∃ a ∈ GlobalTheory.PureType.lat hP H.rt0, ∃ b ∈ GlobalTheory.PureType.lat hP (-H.rt0), a + b = v :=
    fun v => Submodule.mem_sup.1 (by rw [show _ ⊔ _ = ⊤ from hsplit]; trivial)
  have hL : Set.range (φ k) = latG V (γ * h) := (hr k).trans (hm.2.1.trans (Set.image_id _))
  have hL' : Set.range (φ (π k)) = latG V (γ' * h') := (hr (π k)).trans (hm'.2.1.trans (Set.image_id _))
  obtain ⟨u, h1, h2, h3⟩ := exists_of_matched V (γ * h) (γ' * h') δ δ' S l.M (by have := l.three_le; omega) l.Mb _
    l.prod hδ (fun v => by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, ← hL, ← hL']
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨_, hδ2 a⟩
      · rintro ⟨a, ha⟩
        refine ⟨Φ.symm a, ?_⟩
        have e := hδ2 (Φ.symm a)
        rw [LinearEquiv.apply_symm_apply, ha] at e
        have e' := congrArg (fun t => ((δ'⁻¹ : GL (Fin V.rank) D.host.E) : Matrix (Fin V.rank) (Fin V.rank) D.host.E) *ᵥ t) e
        simpa only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] using e'.symm)
    (fun v => by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, ← hL]
      rintro ⟨v, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec v
      exact ⟨_, (hS a ha b hb).symm⟩)
    (fun b hb x hx => by
      rw [← hC.iota.emb.2] at hx
      obtain ⟨x, rfl⟩ := hx
      have hv : b • x ∈ l.Mb.map (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) • (⊤ : Submodule (𝓞 D.host.E) Dw.La) :=
        Submodule.smul_mem_smul hb trivial
      rw [← map_smul]
      refine ⟨φ k (C.F.t k (b • x)), φ (π k) (C.F.t (π k) (b • x)), hm.2.2 _ hv, hm'.2.2 _ hv, ?_⟩
      obtain ⟨a, ha, a', ha', e⟩ := hdec (C.F.t k (b • x))
      obtain ⟨z, hz⟩ := hΦ _ hv a ha a' ha' e.symm
      refine ⟨φ (π k) z, by rw [← SetLike.mem_coe, ← hL']; exact ⟨z, rfl⟩, ?_⟩
      rw [hz, ← e, hS a ha a' ha', map_add, map_nsmul, hδ2])
  refine ⟨δ, (r1 δ).2 ⟨δ', hδ⟩, u, h1, h2, ?_⟩
  rw [hdet] at h3
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_pow]
  exact h3
