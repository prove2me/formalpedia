-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomMain
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:47:36.117152+00:00
-- url     : https://prove2.me/submissions/50914ddc-5b14-4569-8bc0-a1ab883cc33b

import Definitions.hex_3e.hex_30.Def_HodgeComputerFPT_PurityGlobal_CurveCharts
import Theorems.hex_da.hex_56.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityGlobal_openGeomInf

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptCech FptNormContactMap FptNormContactSeed FptGysinClass FptPurityBadLocus

namespace FptPurityGlobal

private lemma basicOpen_ofBase_inf_tkOpen4 {d : ℕ} (hd : 0 < d) (k : Fin 4)
    (P : MvPolynomial (Fin 4) K) (hP : P.IsHomogeneous d) :
    Proj.basicOpen TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) P) ⊓ tkOpen4 k =
      T_K.basicOpen (secToΓ sTK (tkOpen4 k)
        (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) P))) :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomInf).basicOpen_ofBase_inf_tkOpen4 hd k P hP

private theorem W_Z'_open_inf_U1 : U1_x_TK_open.ι ⁻¹ᵁ W_Z'_open = WM'_open :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityGlobal_openGeomInf).W_Z'_open_inf_U1

/-! ### 2.5: Covering Compatibility `W_Z'_open ⊔ U1_x_TK_open = Y'_open` -/

private lemma mem_W_Z'_of_curveOpen_false {x : C_x_TK} (hxY : x ∈ Y'_open)
    (hxU1 : prodDataCxTK.π₁ x ∉ curveU1) (hx0 : prodDataCxTK.π₁ x ∈ curveOpen false)
    (k : Fin 4) (hxk : prodDataCxTK.π₂ x ∈ tkOpen4 k) (hxG : prodDataCxTK.π₂ x ∈ G_open) :
    x ∈ W_Z'_open := by
  have hx_rect0 : x ∈ rect0 k := ⟨hx0, hxk⟩
  obtain ⟨p, hp_eq⟩ : ∃ p : PrimeSpectrum O0Ring, curveGlueData.ι false p = prodDataCxTK.π₁ x := hx0
  have hsOpen : sOpen ∈ p.asIdeal := by
    by_contra hnot
    have hp_bas : p ∈ PrimeSpectrum.basicOpen sOpen := hnot
    rw [← SetLike.mem_coe, ← PrimeSpectrum.localization_away_comap_range R1 sOpen] at hp_bas
    obtain ⟨q, hq⟩ := hp_bas
    apply hxU1
    refine ⟨q, ?_⟩
    change curveGlueData.ι false (Spec.map (CommRingCat.ofHom (algebraMap O0Ring R1)) q) = prodDataCxTK.π₁ x
    rw [← hp_eq]
    exact congrArg (curveGlueData.ι false) hq
  let κx := IsLocalRing.ResidueField (C_x_TK.presheaf.stalk x)
  let ev : Sec sCxTK (rect0 k) →+* κx :=
    (IsLocalRing.residue _).comp (C_x_TK.presheaf.germ (rect0 k) x hx_rect0).hom
  have hev_iff : ∀ f : Sec sCxTK (rect0 k),
      x ∈ C_x_TK.basicOpen (secToΓ sCxTK (rect0 k) f) ↔ ev f ≠ 0 := fun f =>
    (Scheme.mem_basicOpen _ _ _ hx_rect0).trans (IsLocalRing.residue_ne_zero_iff_isUnit _).symm
  let φO0 : O0Ring →+* κx := ev.comp (fromO0 k).toRingHom
  have hφO0_iff : ∀ a : O0Ring, φO0 a ≠ 0 ↔ a ∉ p.asIdeal := fun a => by
    change ev (fromO0 k a) ≠ 0 ↔ a ∉ p.asIdeal
    rw [← hev_iff (fromO0 k a)]
    have h1 : C_x_TK.basicOpen (secToΓ sCxTK (rect0 k) (fromO0 k a)) =
        rect0 k ⊓ prodDataCxTK.π₁ ⁻¹ᵁ curveC.basicOpen (secToΓ sC (curveOpen false) (o0SecEquiv a)) :=
      Scheme.basicOpen_appLE prodDataCxTK.π₁ (rect0 k) (curveOpen false) (prodRect_le_fst _ _ _ _) _
    rw [h1]
    change (x ∈ rect0 k ∧ prodDataCxTK.π₁ x ∈ curveC.basicOpen (secToΓ sC (curveOpen false) (o0SecEquiv a))) ↔ _
    rw [and_iff_right hx_rect0, ← hp_eq]
    have hle0 : (⊤ : (Spec (CommRingCat.of O0Ring)).Opens) ≤ (curveGlueData.ι false) ⁻¹ᵁ curveOpen false :=
      (curveGlueData.ι false).preimage_opensRange.ge
    have h2 := Scheme.basicOpen_appLE (curveGlueData.ι false) ⊤ (curveOpen false) hle0
      (secToΓ sC (curveOpen false) (o0SecEquiv a))
    rw [top_inf_eq] at h2
    change (Spec (CommRingCat.of O0Ring)).basicOpen
        ((curveGlueData.ι false).appLE (curveOpen false) ⊤ hle0 (secToΓ sC (curveOpen false) (o0SecEquiv a))) = _ at h2
    rw [basicOpen_eq_of_affine'] at h2
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of O0Ring)).hom
        ((curveGlueData.ι false).appLE (curveOpen false) ⊤ hle0 (secToΓ sC (curveOpen false) (o0SecEquiv a))) = a :=
      o0SecEquiv.symm_apply_apply a
    rw [hinv] at h2
    change p ∈ (curveGlueData.ι false) ⁻¹ᵁ curveC.basicOpen _ ↔ _
    rw [← h2]
    exact Iff.rfl
  have hker : ∀ a ∈ p.asIdeal, φO0 a = 0 := fun a ha =>
    by_contra fun hne => (hφO0_iff a).mp hne ha
  let ψ : O0Ring ⧸ p.asIdeal →+* κx := Ideal.Quotient.lift p.asIdeal φO0 hker
  have hψ_K : ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal)) =
      ev.comp ((fromTK0 k).toRingHom.comp (algebraMap K (TKChartRing k))) := by
    ext c
    change ev (fromO0 k (algebraMap K O0Ring c)) = ev (fromTK0 k (algebraMap K (TKChartRing k) c))
    rw [(fromO0 k).commutes c, (fromTK0 k).commutes c]
  obtain ⟨i, s, R, hs_not, hmod⟩ := exists_tildeG0_at_prime p hsOpen
  have heval := congrArg (MvPolynomial.eval₂Hom ψ (fun j => ev (coord0 k j))) hmod
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_map_hom] at heval
  have hLHS1 : MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk p.asIdeal)) (fun j => ev (coord0 k j)) (tildeG0 i) =
      ev (dehom0 k (tildeG0 i)) := by
    change MvPolynomial.eval₂ (ev.comp (fromO0 k).toRingHom) (fun j => ev (coord0 k j)) (tildeG0 i) = _
    exact (MvPolynomial.hom_eval₂ (tildeG0 i) (fromO0 k).toRingHom ev (coord0 k)).symm
  have hRHS_G : MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) G =
      ev (fromTK0 k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) := by
    rw [hψ_K]
    change MvPolynomial.eval₂ ((ev.comp (fromTK0 k).toRingHom).comp (algebraMap K (TKChartRing k)))
        (fun j => (ev.comp (fromTK0 k).toRingHom) (tkCoordAlg k j)) G = _
    exact (MvPolynomial.hom_eval₂ G (algebraMap K (TKChartRing k)) (ev.comp (fromTK0 k).toRingHom) (tkCoordAlg k)).symm
  have hG_ne : ev (fromTK0 k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) ≠ 0 := by
    rw [← hev_iff]
    have happ := Scheme.basicOpen_appLE prodDataCxTK.π₂ (rect0 k) (tkOpen4 k)
      (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)))
    change x ∈ C_x_TK.basicOpen (prodDataCxTK.π₂.appLE (tkOpen4 k) (rect0 k) (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G))))
    rw [happ]
    refine ⟨hx_rect0, ?_⟩
    change prodDataCxTK.π₂ x ∈ T_K.basicOpen _
    rw [← basicOpen_ofBase_inf_tkOpen4 G_deg_pos k G G_isHomogeneous]
    exact ⟨hxG, hxk⟩
  have hs_ne : ψ (Ideal.Quotient.mk p.asIdeal s) ≠ 0 := (hφO0_iff s).mpr hs_not
  have hprod_ne : ev (dehom0 k (tildeG0 i)) *
      MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) R ≠ 0 := by
    change MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk p.asIdeal)) (fun j => ev (coord0 k j)) (tildeG0 i) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) R =
      ψ (Ideal.Quotient.mk p.asIdeal s) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (O0Ring ⧸ p.asIdeal))) (fun j => ev (coord0 k j)) G at heval
    rw [hLHS1, hRHS_G] at heval
    rw [heval]
    exact mul_ne_zero hs_ne hG_ne
  have hti_ne : ev (dehom0 k (tildeG0 i)) ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hx_open : x ∈ openTildeG0 i k := (hev_iff (dehom0 k (tildeG0 i))).mpr hti_ne
  exact ⟨Or.inl (Or.inr (Opens.mem_iSup.mpr ⟨(i, k), hx_open⟩)), hxY⟩

private lemma mem_W_Z'_of_curveOpen_true {x : C_x_TK} (hxY : x ∈ Y'_open)
    (hxnot0 : prodDataCxTK.π₁ x ∉ curveOpen false) (hxInf : prodDataCxTK.π₁ x ∈ curveOpen true)
    (k : Fin 4) (hxk : prodDataCxTK.π₂ x ∈ tkOpen4 k) (hxG : prodDataCxTK.π₂ x ∈ G_open) :
    x ∈ W_Z'_open := by
  have hx_rectInf : x ∈ rectInf k := ⟨hxInf, hxk⟩
  obtain ⟨q, hq_eq⟩ : ∃ q : PrimeSpectrum OInfRing, curveGlueData.ι true q = prodDataCxTK.π₁ x := hxInf
  have htOInf : tOInf ∈ q.asIdeal := by
    by_contra hnot
    have hq_bas : q ∈ PrimeSpectrum.basicOpen tOInf := hnot
    rw [← SetLike.mem_coe, ← PrimeSpectrum.localization_away_comap_range OInfAwayT tOInf] at hq_bas
    obtain ⟨z', hz'⟩ := hq_bas
    let z'' : Spec (CommRingCat.of OInfAwayT) := z'
    let z : Spec (CommRingCat.of O0AwayT) := Spec.map (CommRingCat.ofHom overlapAlgEquiv.toRingHom) z''
    have hz_eq : overlapToC z = prodDataCxTK.π₁ x := by
      rw [overlapToC_eq_true]
      have hmor : Spec.map (CommRingCat.ofHom overlapAlgEquiv.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (overlapAlgEquiv.symm.toAlgHom.comp
              (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).toRingHom) =
          Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) := by
        rw [← Spec.map_comp]
        congr 1; apply CommRingCat.hom_ext; ext b
        exact overlapAlgEquiv.apply_symm_apply _
      have hpt : (Spec.map (CommRingCat.ofHom (overlapAlgEquiv.symm.toAlgHom.comp
            (IsScalarTower.toAlgHom K OInfRing OInfAwayT)).toRingHom) ≫ curveGlueData.ι true) z =
          (Spec.map (CommRingCat.ofHom (algebraMap OInfRing OInfAwayT)) ≫ curveGlueData.ι true) z'' := by
        dsimp only [z]
        rw [← Scheme.Hom.comp_apply, ← Category.assoc, hmor]
      rw [hpt]
      change curveGlueData.ι true (PrimeSpectrum.comap (algebraMap OInfRing OInfAwayT) z') = prodDataCxTK.π₁ x
      rw [hz', hq_eq]
    have hmem_ov : prodDataCxTK.π₁ x ∈ overlapToC.opensRange := ⟨z, hz_eq⟩
    rw [overlapToC_opensRange] at hmem_ov
    exact hxnot0 hmem_ov.1
  let κx := IsLocalRing.ResidueField (C_x_TK.presheaf.stalk x)
  let ev : Sec sCxTK (rectInf k) →+* κx :=
    (IsLocalRing.residue _).comp (C_x_TK.presheaf.germ (rectInf k) x hx_rectInf).hom
  have hev_iff : ∀ f : Sec sCxTK (rectInf k),
      x ∈ C_x_TK.basicOpen (secToΓ sCxTK (rectInf k) f) ↔ ev f ≠ 0 := fun f =>
    (Scheme.mem_basicOpen _ _ _ hx_rectInf).trans (IsLocalRing.residue_ne_zero_iff_isUnit _).symm
  let φOInf : OInfRing →+* κx := ev.comp (fromOInf k).toRingHom
  have hφOInf_iff : ∀ b : OInfRing, φOInf b ≠ 0 ↔ b ∉ q.asIdeal := fun b => by
    change ev (fromOInf k b) ≠ 0 ↔ b ∉ q.asIdeal
    rw [← hev_iff (fromOInf k b)]
    have h1 : C_x_TK.basicOpen (secToΓ sCxTK (rectInf k) (fromOInf k b)) =
        rectInf k ⊓ prodDataCxTK.π₁ ⁻¹ᵁ curveC.basicOpen (secToΓ sC (curveOpen true) (oInfSecEquiv b)) :=
      Scheme.basicOpen_appLE prodDataCxTK.π₁ (rectInf k) (curveOpen true) (prodRect_le_fst _ _ _ _) _
    rw [h1]
    change (x ∈ rectInf k ∧ prodDataCxTK.π₁ x ∈ curveC.basicOpen (secToΓ sC (curveOpen true) (oInfSecEquiv b))) ↔ _
    rw [and_iff_right hx_rectInf, ← hq_eq]
    have hleInf : (⊤ : (Spec (CommRingCat.of OInfRing)).Opens) ≤ (curveGlueData.ι true) ⁻¹ᵁ curveOpen true :=
      (curveGlueData.ι true).preimage_opensRange.ge
    have h2 := Scheme.basicOpen_appLE (curveGlueData.ι true) ⊤ (curveOpen true) hleInf
      (secToΓ sC (curveOpen true) (oInfSecEquiv b))
    rw [top_inf_eq] at h2
    change (Spec (CommRingCat.of OInfRing)).basicOpen
        ((curveGlueData.ι true).appLE (curveOpen true) ⊤ hleInf (secToΓ sC (curveOpen true) (oInfSecEquiv b))) = _ at h2
    rw [basicOpen_eq_of_affine'] at h2
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of OInfRing)).hom
        ((curveGlueData.ι true).appLE (curveOpen true) ⊤ hleInf (secToΓ sC (curveOpen true) (oInfSecEquiv b))) = b :=
      oInfSecEquiv.symm_apply_apply b
    rw [hinv] at h2
    change q ∈ (curveGlueData.ι true) ⁻¹ᵁ curveC.basicOpen _ ↔ _
    rw [← h2]
    exact Iff.rfl
  have hker : ∀ b ∈ q.asIdeal, φOInf b = 0 := fun b hb =>
    by_contra fun hne => (hφOInf_iff b).mp hne hb
  let ψ : OInfRing ⧸ q.asIdeal →+* κx := Ideal.Quotient.lift q.asIdeal φOInf hker
  have hψ_K : ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal)) =
      ev.comp ((fromTKInf k).toRingHom.comp (algebraMap K (TKChartRing k))) := by
    ext c
    change ev (fromOInf k (algebraMap K OInfRing c)) = ev (fromTKInf k (algebraMap K (TKChartRing k) c))
    rw [(fromOInf k).commutes c, (fromTKInf k).commutes c]
  obtain ⟨j, s, R, hs_not, hmod⟩ := exists_tildeGInf_at_prime q htOInf
  have heval := congrArg (MvPolynomial.eval₂Hom ψ (fun m => ev (coordInf k m))) hmod
  simp only [map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_map_hom] at heval
  have hLHS1 : MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk q.asIdeal)) (fun m => ev (coordInf k m)) (tildeGInf j) =
      ev (dehomInf k (tildeGInf j)) := by
    change MvPolynomial.eval₂ (ev.comp (fromOInf k).toRingHom) (fun m => ev (coordInf k m)) (tildeGInf j) = _
    exact (MvPolynomial.hom_eval₂ (tildeGInf j) (fromOInf k).toRingHom ev (coordInf k)).symm
  have hRHS_G : MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) G =
      ev (fromTKInf k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) := by
    rw [hψ_K]
    change MvPolynomial.eval₂ ((ev.comp (fromTKInf k).toRingHom).comp (algebraMap K (TKChartRing k)))
        (fun m => (ev.comp (fromTKInf k).toRingHom) (tkCoordAlg k m)) G = _
    exact (MvPolynomial.hom_eval₂ G (algebraMap K (TKChartRing k)) (ev.comp (fromTKInf k).toRingHom) (tkCoordAlg k)).symm
  have hG_ne : ev (fromTKInf k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)) ≠ 0 := by
    rw [← hev_iff]
    have happ := Scheme.basicOpen_appLE prodDataCxTK.π₂ (rectInf k) (tkOpen4 k)
      (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G)))
    change x ∈ C_x_TK.basicOpen (prodDataCxTK.π₂.appLE (tkOpen4 k) (rectInf k) (prodRect_le_snd _ _ _ _)
      (secToΓ sTK (tkOpen4 k) (tkChartSecEquiv k (MvPolynomial.eval₂ (algebraMap K (TKChartRing k)) (tkCoordAlg k) G))))
    rw [happ]
    refine ⟨hx_rectInf, ?_⟩
    change prodDataCxTK.π₂ x ∈ T_K.basicOpen _
    rw [← basicOpen_ofBase_inf_tkOpen4 G_deg_pos k G G_isHomogeneous]
    exact ⟨hxG, hxk⟩
  have hs_ne : ψ (Ideal.Quotient.mk q.asIdeal s) ≠ 0 := (hφOInf_iff s).mpr hs_not
  have hprod_ne : ev (dehomInf k (tildeGInf j)) *
      MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) R ≠ 0 := by
    change MvPolynomial.eval₂ (ψ.comp (Ideal.Quotient.mk q.asIdeal)) (fun m => ev (coordInf k m)) (tildeGInf j) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) R =
      ψ (Ideal.Quotient.mk q.asIdeal s) *
        MvPolynomial.eval₂ (ψ.comp (algebraMap K (OInfRing ⧸ q.asIdeal))) (fun m => ev (coordInf k m)) G at heval
    rw [hLHS1, hRHS_G] at heval
    rw [heval]
    exact mul_ne_zero hs_ne hG_ne
  have htj_ne : ev (dehomInf k (tildeGInf j)) ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hx_open : x ∈ openTildeGInf j k := (hev_iff (dehomInf k (tildeGInf j))).mpr htj_ne
  exact ⟨Or.inr (Opens.mem_iSup.mpr ⟨(j, k), hx_open⟩), hxY⟩

/-- `W_Z'_open` and `U₁ ×_K T_K` jointly cover all of `Y'_open`! -/
theorem W_Z'_open_sup_U1 : W_Z'_open ⊔ U1_x_TK_open = Y'_open := by
  apply le_antisymm
  · exact sup_le W_Z'_open_le_Y'_open U1_x_TK_open_le_Y'_open
  · intro x hxY
    by_cases hxU1 : x ∈ U1_x_TK_open
    · exact Or.inr hxU1
    · left
      have hxUFG : prodDataCxTK.π₂ x ∈ U_FG_open := hxY.resolve_left hxU1
      rcases hxUFG with hxA0 | hxG
      · exact A0_le_W_Z'_open hxA0
      · have htk_cov : prodDataCxTK.π₂ x ∈ ⨆ k : Fin 4, tkOpen4 k := by
          rw [iSup_tkOpen4_eq_top]; trivial
        obtain ⟨k, hxk⟩ := Opens.mem_iSup.mp htk_cov
        by_cases hx0 : prodDataCxTK.π₁ x ∈ curveOpen false
        · exact mem_W_Z'_of_curveOpen_false hxY hxU1 hx0 k hxk hxG
        · have hc_cov : prodDataCxTK.π₁ x ∈ ⨆ b : Bool, curveOpen b := by
            rw [iSup_curveOpen_eq_top]; trivial
          obtain ⟨b, hxb⟩ := Opens.mem_iSup.mp hc_cov
          cases b
          · exact (hx0 hxb).elim
          · exact mem_W_Z'_of_curveOpen_true hxY hx0 hxb k hxk hxG

private def covWM'_ambient : FinAffineCover (U1_x_TK_open.ι ''ᵁ WM'_open).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun a : Fin covWM'.m => U1_x_TK_open.ι ''ᵁ (WM'_open.ι ''ᵁ covWM'.open_ a))
    (fun a x hx => by
      rcases hx with ⟨y, ⟨z, _, rfl⟩, rfl⟩
      exact ⟨WM'_open.ι z, z.2, rfl⟩)
    (fun a =>
      U1_x_TK_open.ι.isAffineOpen_iff_of_isOpenImmersion.mpr
        (WM'_open.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (covWM'.isAffine a)))
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ a : Fin covWM'.m, U1_x_TK_open.ι ''ᵁ (WM'_open.ι ''ᵁ covWM'.open_ a) ↔
        x ∈ U1_x_TK_open.ι ''ᵁ WM'_open
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨a, y, ⟨z, _, rfl⟩, rfl⟩
        exact ⟨WM'_open.ι z, z.2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hmem : (⟨y, hy⟩ : WM') ∈ ⨆ a : Fin covWM'.m, covWM'.open_ a := by
          rw [covWM'.covers]; trivial
        obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hmem
        exact ⟨a, y, ⟨⟨y, hy⟩, ha, rfl⟩, rfl⟩)

private def covTildeG0 :
    FinAffineCover (⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun a : Fin (n0 * 4) => openTildeG0 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    (fun a => le_iSup_of_le (finProdFinEquiv.symm a) (le_refl _))
    (fun a => isAffineOpen_openTildeG0 _ _)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ a : Fin (n0 * 4), openTildeG0 (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 ↔
        x ∈ ⨆ ik : Fin n0 × Fin 4, openTildeG0 ik.1 ik.2
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨finProdFinEquiv.symm a, ha⟩
      · rintro ⟨ik, hik⟩
        refine ⟨finProdFinEquiv ik, ?_⟩
        simpa only [Equiv.symm_apply_apply] using hik)

private def covTildeGInf :
    FinAffineCover (⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2).toScheme :=
  FinAffineCover.ofOpensFamily
    (fun a : Fin (nInf * 4) => openTildeGInf (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2)
    (fun a => le_iSup_of_le (finProdFinEquiv.symm a) (le_refl _))
    (fun a => isAffineOpen_openTildeGInf _ _)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ a : Fin (nInf * 4), openTildeGInf (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 ↔
        x ∈ ⨆ jk : Fin nInf × Fin 4, openTildeGInf jk.1 jk.2
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨finProdFinEquiv.symm a, ha⟩
      · rintro ⟨jk, hjk⟩
        refine ⟨finProdFinEquiv jk, ?_⟩
        simpa only [Equiv.symm_apply_apply] using hjk)

theorem hWZ'_cov : Nonempty (FinAffineCover W_Z'_open.toScheme) :=
  let covRaw : FinAffineCover W_Z'_raw.toScheme :=
    ((covWM'_ambient.sumOpens (Classical.choice hCxA0_cov)).sumOpens covTildeG0).sumOpens covTildeGInf
  ⟨covRaw.interOpens (Classical.choice hY'_cov)⟩

end FptPurityGlobal

end

theorem solution : FptPurityGlobal.PurityGlobalOpenGeomBundle where
  W_Z'_open_inf_U1 := FptPurityGlobal.W_Z'_open_inf_U1
  W_Z'_open_sup_U1 := FptPurityGlobal.W_Z'_open_sup_U1
  hWZ'_cov := FptPurityGlobal.hWZ'_cov
