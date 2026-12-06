-- Prove2me | solution 1 for GlobalTheory.T.matrixHomLattice_le_span_ideal_hom_image
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:57:09.287456+00:00
-- url     : https://prove2.me/submissions/93d9bc9e-c65c-4dd6-b11a-9aa51afb75b3

import Mathlib
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_0a.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImageStatement
import Theorems.hex_29.hex_ba.Thm_GlobalTheory_VolOnto_den_of_int
import Theorems.hex_e9.hex_97.Thm_GlobalTheory_VolOnto_exists_inv_of_notMem
import Theorems.hex_b0.hex_3c.Thm_GlobalTheory_VolOnto_mem_colSpan_iff
import Theorems.hex_9b.hex_40.Thm_GlobalTheory_VolOnto_uniform_den
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
namespace GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
theorem exists_unit_cols {W : Type} [CommRing W] [IsLocalRing W] {k : ℕ} (G : Set (Fin k → W))
    (hG : Submodule.span W G = ⊤) :
    ∃ T : Matrix (Fin k) (Fin k) W, IsUnit T.det ∧ ∀ j, (fun i => T i j) ∈ G := by
  classical
  let r := IsLocalRing.residue W
  let red : (Fin k → W) → (Fin k → IsLocalRing.ResidueField W) := fun c i => r (c i)
  have hred : ∀ c ∈ Submodule.span W G,
      red c ∈ Submodule.span (IsLocalRing.ResidueField W) (red '' G) := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero =>
      have : red 0 = 0 := by ext i; simp [red]
      rw [this]; exact Submodule.zero_mem _
    | add x y _ _ hx hy =>
      have : red (x + y) = red x + red y := by ext i; simp [red]
      rw [this]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : red (a • x) = r a • red x := by
        ext i
        simp only [red, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx
  have htop : Submodule.span (IsLocalRing.ResidueField W) (red '' G) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    choose c hc using fun i => IsLocalRing.residue_surjective (v i)
    have : red c = v := funext hc
    rw [← this]
    exact hred c (hG ▸ Submodule.mem_top)
  obtain ⟨b, hbG, hbs, hbli⟩ := exists_linearIndependent (IsLocalRing.ResidueField W) (red '' G)
  let bs := Module.Basis.mk hbli (by rw [Subtype.range_coe, hbs, htop])
  haveI : Fintype b := Module.Basis.fintypeIndexOfRankLtAleph0 bs (by simp)
  have hcard : Fintype.card (Fin k) = Fintype.card b := by
    have := Module.finrank_eq_card_basis bs
    simpa using this
  let e : Fin k ≃ b := Fintype.equivOfCardEq hcard
  have hex : ∀ j : Fin k, ∃ c ∈ G, red c = ((e j : b) : Fin k → IsLocalRing.ResidueField W) := by
    intro j
    obtain ⟨c, hc, h⟩ := hbG (e j).2
    exact ⟨c, hc, h⟩
  choose c hcG hcr using hex
  refine ⟨Matrix.of fun i j => c j i, ?_, fun j => hcG j⟩
  let bs' := bs.reindex e.symm
  have hT : (Matrix.of fun i j => c j i : Matrix (Fin k) (Fin k) W).map r =
      (Pi.basisFun (IsLocalRing.ResidueField W) (Fin k)).toMatrix bs' := by
    ext i j
    have := congrFun (hcr j) i
    simpa [Module.Basis.toMatrix_apply, bs', bs, red] using this
  have hU : IsUnit ((Pi.basisFun (IsLocalRing.ResidueField W) (Fin k)).toMatrix bs').det :=
    Matrix.isUnit_det_of_right_inverse (Module.Basis.toMatrix_mul_toMatrix_flip _ _)
  rw [← hT] at hU
  have h2 : r (Matrix.of fun i j => c j i : Matrix (Fin k) (Fin k) W).det =
      ((Matrix.of fun i j => c j i : Matrix (Fin k) (Fin k) W).map r).det := RingHom.map_det r _
  rw [← h2] at hU
  exact isUnit_of_map_unit r _ hU
end GlobalTheory.VolOnto
end
end
section
noncomputable section
namespace GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
section Main
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]
theorem exists_frame {k : ℕ} (ρ : E →+* Qq) (N : Submodule O (Fin k → E))
    (a : Matrix (Fin k) (Fin k) Qq) (ha : IsUnit a.det)
    (hNa : Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → E))) = colSpan W a) :
    ∃ (B : Matrix (Fin k) (Fin k) E) (T : Matrix (Fin k) (Fin k) W), IsUnit T.det ∧
      (∀ j, (fun i => B i j) ∈ N) ∧ B.map ρ = a * T.map (algebraMap W Qq) := by
  classical
  let f : (Fin k → W) → (Fin k → Qq) := fun c => a *ᵥ (fun i => algebraMap W Qq (c i))
  have hinj : Function.Injective f := by
    intro c c' h
    have h2 : a⁻¹ *ᵥ (f c) = a⁻¹ *ᵥ (f c') := by rw [h]
    simp only [f, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ha, Matrix.one_mulVec] at h2
    funext i
    exact IsFractionRing.injective W Qq (congrFun h2 i)
  have hadd : ∀ c c', f (c + c') = f c + f c' := by
    intro c c'
    simp only [f, ← Matrix.mulVec_add]
    congr 1
    ext i
    simp
  have hsmul : ∀ (w : W) c, f (w • c) = w • f c := by
    intro w c
    simp only [f]
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    simp [Algebra.smul_def]
  let G : Set (Fin k → W) := {c | f c ∈ (fun x i => ρ (x i)) '' (N : Set (Fin k → E))}
  have hlift : ∀ y ∈ Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → E))),
      ∃ c ∈ Submodule.span W G, f c = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      have hm : x ∈ colSpan W a := hNa ▸ Submodule.subset_span hx
      obtain ⟨c, rfl⟩ := (mem_colSpan_iff a x).1 hm
      exact ⟨c, Submodule.subset_span hx, rfl⟩
    | zero =>
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      have h0 : (fun i : Fin k => algebraMap W Qq ((0 : Fin k → W) i)) = 0 := by ext i; simp
      simp only [f, h0, Matrix.mulVec_zero]
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨c', hc', rfl⟩ := hy
      exact ⟨c + c', Submodule.add_mem _ hc hc', hadd c c'⟩
    | smul w x _ hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      exact ⟨w • c, Submodule.smul_mem _ _ hc, hsmul w c⟩
  have hG : Submodule.span W G = ⊤ := by
    refine eq_top_iff.2 fun c _ => ?_
    have hm : f c ∈ colSpan W a := (mem_colSpan_iff a _).2 ⟨c, rfl⟩
    rw [← hNa] at hm
    obtain ⟨c', hc', h⟩ := hlift _ hm
    exact hinj h ▸ hc'
  obtain ⟨T, hT, hcols⟩ := exists_unit_cols G hG
  choose n hn hnf using hcols
  refine ⟨Matrix.of fun i j => n j i, T, hT, fun j => hn j, ?_⟩
  ext i j
  have := congrFun (hnf j) i
  simpa [f, Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
end Main
end GlobalTheory.VolOnto
end
end
section
noncomputable section
namespace GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
section Main
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]
theorem homLat_le_span (P : HeightOneSpectrum O) {p : ℕ} (ρ : E →+* Qq) (hp : Irreducible (p : W))
    (h1 : ∀ x : O, ∃ y : W, ρ (algebraMap O E x) = algebraMap W Qq y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y))
    {k k' : ℕ} (N : Submodule O (Fin k → E)) (N' : Submodule O (Fin k' → E)) (hN : N.FG)
    (a : Matrix (Fin k) (Fin k) Qq) (ha : IsUnit a.det)
    (hNa : Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → E))) = colSpan W a)
    (Y : Set (Matrix (Fin k') (Fin k) E))
    (hY : ∀ A : Matrix (Fin k') (Fin k) E, (∀ n ∈ N, A *ᵥ n ∈ N') →
      ∃ t : O, t ∉ P.asIdeal ∧ algebraMap O E t • A ∈ Y) :
    homLat W (colSpan W a) (Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E)))) ≤
      Submodule.span W ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' Y) := by
  classical
  obtain ⟨B, T, hT, hB, hBa⟩ := exists_frame (W := W) ρ N a ha hNa
  have hdet : IsUnit (B.map ρ).det := by
    rw [hBa, Matrix.det_mul]
    refine ha.mul ?_
    have : (T.map (algebraMap W Qq)).det = algebraMap W Qq T.det := (RingHom.map_det _ _).symm
    rw [this]
    exact hT.map _
  have hBdet : IsUnit B.det := by
    have h2 : ρ B.det = (B.map ρ).det := RingHom.map_det ρ B
    rw [← h2] at hdet
    exact isUnit_iff_ne_zero.2 fun h0 => by simp [h0] at hdet
  have hBB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ hBdet
  have hBB' : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ hBdet
  have hRB : (B⁻¹).map ρ * B.map ρ = 1 := by
    rw [← Matrix.map_mul, hBB, Matrix.map_one _ (map_zero _) (map_one _)]
  have hBR : B.map ρ * (B⁻¹).map ρ = 1 := by
    rw [← Matrix.map_mul, hBB', Matrix.map_one _ (map_zero _) (map_one _)]
  have hTT : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv _ hT
  have hRa : (B⁻¹).map ρ * a = (T⁻¹).map (algebraMap W Qq) := by
    have h3 : a = B.map ρ * (T⁻¹).map (algebraMap W Qq) := by
      rw [hBa, Matrix.mul_assoc, ← Matrix.map_mul, hTT, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
    rw [h3, ← Matrix.mul_assoc, hRB, Matrix.one_mul]
  have hint : ∀ n ∈ N, ∀ j, ∃ w : W, ρ ((B⁻¹ *ᵥ n) j) = algebraMap W Qq w := by
    intro n hn j
    have hm : (fun i => ρ (n i)) ∈ colSpan W a := hNa ▸ Submodule.subset_span ⟨n, hn, rfl⟩
    obtain ⟨c, hc⟩ := (mem_colSpan_iff a _).1 hm
    refine ⟨(T⁻¹ *ᵥ c) j, ?_⟩
    have e1 : ρ ((B⁻¹ *ᵥ n) j) = ((B⁻¹).map ρ *ᵥ (fun i => ρ (n i))) j := RingHom.map_mulVec ρ _ _ j
    have e2 : algebraMap W Qq ((T⁻¹ *ᵥ c) j) = ((T⁻¹).map (algebraMap W Qq) *ᵥ (fun i => algebraMap W Qq (c i))) j :=
      RingHom.map_mulVec _ _ _ j
    rw [e1, e2, hc, Matrix.mulVec_mulVec, hRa]
  intro x hx
  have hdec : x = ∑ j, vecMulVec (x *ᵥ (fun i => ρ (B i j))) ((B⁻¹).map ρ j) := by
    have h4 : x = (x * B.map ρ) * (B⁻¹).map ρ := by rw [Matrix.mul_assoc, hBR, Matrix.mul_one]
    conv_lhs => rw [h4]
    ext i l
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [hdec]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨s, hs, hden⟩ := uniform_den P N hN
    (((LinearMap.proj j : (Fin k → E) →ₗ[E] E) ∘ₗ (B⁻¹).mulVecLin).restrictScalars O) (fun n hn => by
      obtain ⟨w, hw⟩ := hint n hn j
      exact den_of_int P ρ h1 _ w hw)
  have hcol : x *ᵥ (fun i => ρ (B i j)) ∈
      Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E))) :=
    hx _ (hNa ▸ Submodule.subset_span ⟨fun i => B i j, hB j, rfl⟩)
  suffices key : ∀ l ∈ Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → E))),
      vecMulVec l ((B⁻¹).map ρ j) ∈
        Submodule.span W ((fun A : Matrix (Fin k') (Fin k) E => A.map ρ) '' Y) from key _ hcol
  intro l hl
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨n', hn', rfl⟩ := hl
    let A : Matrix (Fin k') (Fin k) E := algebraMap O E s • vecMulVec n' (B⁻¹ j)
    have hA : ∀ n ∈ N, A *ᵥ n ∈ N' := by
      intro n hn
      obtain ⟨r, hr⟩ := hden n hn
      have e : A *ᵥ n = r • n' := by
        have hr' : algebraMap O E s * (B⁻¹ *ᵥ n) j = algebraMap O E r := hr
        ext i
        simp only [A, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, Pi.smul_apply, smul_eq_mul,
          Algebra.smul_def]
        rw [← hr']
        simp [Matrix.mulVec, mul_comm, mul_assoc, mul_left_comm]
      rw [e]
      exact N'.smul_mem r hn'
    obtain ⟨t, ht, htY⟩ := hY A hA
    obtain ⟨u, hu⟩ := exists_inv_of_notMem P ρ hp h1
      (show t * s ∉ P.asIdeal from fun hm => (P.isPrime.mem_or_mem hm).elim ht hs)
    have e : vecMulVec (fun i => ρ (n' i)) ((B⁻¹).map ρ j) = u • (algebraMap O E t • A).map ρ := by
      ext i l
      simp only [A, Matrix.vecMulVec_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
        Algebra.smul_def] at hu ⊢
      linear_combination (-(ρ (n' i) * ρ (B⁻¹ j l))) * hu
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, htY, rfl⟩)
  | zero =>
    have : vecMulVec (0 : Fin k' → Qq) ((B⁻¹).map ρ j) = 0 := by ext i l; simp [Matrix.vecMulVec_apply]
    rw [this]; exact Submodule.zero_mem _
  | add l l' _ _ hl hl' =>
    have : vecMulVec (l + l') ((B⁻¹).map ρ j) = vecMulVec l ((B⁻¹).map ρ j) + vecMulVec l' ((B⁻¹).map ρ j) := by
      ext i m; simp [Matrix.vecMulVec_apply, add_mul]
    rw [this]; exact Submodule.add_mem _ hl hl'
  | smul w l _ hl =>
    have : vecMulVec (w • l) ((B⁻¹).map ρ j) = w • vecMulVec l ((B⁻¹).map ρ j) := by
      ext i m; simp [Matrix.vecMulVec_apply, Algebra.smul_def, mul_assoc]
    rw [this]; exact Submodule.smul_mem _ _ hl
end Main
end GlobalTheory.VolOnto
end
end
section
noncomputable section
namespace GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
theorem homLat_le_span_YYl : ∀ (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (p : ℕ) (hp : Irreducible (p : W)) (ρ : D.host.E →+* Qq) (hA : Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E)) (h1 : ∀ x : 𝓞 D.host.E, ∃ y : W, ρ x = algebraMap W Qq y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y)) {k k' : ℕ} (N : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin k' → D.host.E)) (hN : N.FG) (hN' : N'.FG) (hsN : Submodule.span D.host.E (N : Set (Fin k → D.host.E)) = ⊤) (hsN' : Submodule.span D.host.E (N' : Set (Fin k' → D.host.E)) = ⊤) (a : Matrix (Fin k) (Fin k) Qq) (b : Matrix (Fin k') (Fin k') Qq) (ha : IsUnit a.det) (hb : IsUnit b.det) (hNa : Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → D.host.E))) = colSpan W a) (hNb : Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → D.host.E))) = colSpan W b), homLat W (colSpan W a) (colSpan W b) ≤ Submodule.span W ((fun A : Matrix (Fin k') (Fin k) D.host.E => A.map ρ) '' (TaylorLogMetric.YYl D N N' : Set (Matrix (Fin k') (Fin k) D.host.E))) := by
  intro D P W Qq _ _ _ _ _ _ p hp ρ hA h1 k k' N N' hN _ _ _ a b ha _ hNa hNb
  rw [← hNb]
  have h1mem : (1 : D.host.E) ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) := by
    rw [hA]
    exact ⟨1, P.asIdeal.primeCompl.one_mem, by simpa using Submodule.one_le.1 le_rfl⟩
  obtain ⟨t, ht, htA⟩ := h1mem
  refine homLat_le_span P ρ hp h1 N N' hN a ha hNa _ fun A hAN => ⟨t, ht, ?_⟩
  refine Submodule.subset_span ⟨t • (1 : D.host.E), htA, A, Submodule.subset_span hAN, ?_⟩
  rw [Algebra.smul_def, mul_one]
end GlobalTheory.VolOnto
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (P : HeightOneSpectrum (𝓞 D.host.E)) {W Qq : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq] (p : ℕ) (hp : Irreducible (p : W)) (ρ : D.host.E →+* Qq) (hA : Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) = Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E)) (h1 : ∀ x : 𝓞 D.host.E, ∃ y : W, ρ x = algebraMap W Qq y ∧ (x ∈ P.asIdeal ↔ (p : W) ∣ y)) {k k' : ℕ} (N : Submodule (𝓞 D.host.E) (Fin k → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin k' → D.host.E)) (hN : N.FG) (hN' : N'.FG) (hsN : Submodule.span D.host.E (N : Set (Fin k → D.host.E)) = ⊤) (hsN' : Submodule.span D.host.E (N' : Set (Fin k' → D.host.E)) = ⊤) (a : Matrix (Fin k) (Fin k) Qq) (b : Matrix (Fin k') (Fin k') Qq) (ha : IsUnit a.det) (hb : IsUnit b.det) (hNa : Submodule.span W ((fun x i => ρ (x i)) '' (N : Set (Fin k → D.host.E))) = colSpan W a) (hNb : Submodule.span W ((fun x i => ρ (x i)) '' (N' : Set (Fin k' → D.host.E))) = colSpan W b), homLat W (colSpan W a) (colSpan W b) ≤ Submodule.span W ((fun A : Matrix (Fin k') (Fin k) D.host.E => A.map ρ) '' (TaylorLogMetric.YYl D N N' : Set (Matrix (Fin k') (Fin k) D.host.E))) := by
  first | exact @GlobalTheory.VolOnto.homLat_le_span_YYl | exact GlobalTheory.VolOnto.homLat_le_span_YYl | (intros; apply GlobalTheory.VolOnto.homLat_le_span_YYl <;> assumption)
