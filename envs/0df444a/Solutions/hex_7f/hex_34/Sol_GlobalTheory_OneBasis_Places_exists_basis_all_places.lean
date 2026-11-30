-- Prove2me | solution 1 for GlobalTheory.OneBasis.Places.exists_basis_all_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:43:22.796134+00:00
-- url     : https://prove2.me/submissions/3b2c2395-8f90-433f-9c07-594d8aa90527

import Mathlib
import Definitions.hex_0e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFrameIff
import Definitions.hex_3c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMatrixBasisAllPlacesTorsionDet
import Theorems.hex_39.hex_a3.Thm_GlobalTheory_OneBasis_Places_val_comap
import Theorems.hex_57.hex_25.Thm_GlobalTheory_OneBasis_Places_exists_lift
import Theorems.hex_13.hex_5f.Thm_GlobalTheory_OneBasis_Places_det_mem
import Theorems.hex_79.hex_72.Thm_GlobalTheory_OneBasis_Places_exists_det_unit
import Theorems.hex_9a.hex_cd.Thm_GlobalTheory_OneBasis_Places_det_split
import Theorems.hex_93.hex_75.Thm_GlobalTheory_OneBasis_Places_coord_mem
import Theorems.hex_d0.hex_20.Thm_GlobalTheory_OneBasis_Places_coord_prim
import Theorems.hex_10.hex_c6.Thm_GlobalTheory_OneBasis_Places_torsHs_pow
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_29.hex_eb.Thm_GlobalTheory_OneBasis_valuation_eq_one_iff
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.LN GlobalTheory.Ex GlobalTheory.OneBasis
open GlobalTheory GlobalTheory.OneBasis GlobalTheory.OneBasis.Places
namespace GlobalTheory.OneBasis.Places
theorem _root_.solution : ∀ (K : Type) [Field K] (r : ℕ) (T : Tab K r) (N n d : ℕ) (κ : K) (P : Set (ValuationSubring K)) (S₀ : ValuationSubring K), 1 ≤ N → 1 ≤ n → 1 ≤ d → S₀ ∈ P → T.Full N n → (∀ S ∈ P, ∃ (K' : Type) (_ : Field K') (σ : K →+* K') (O : ValuationSubring K') (T' : Tab K' r) (B : Matrix (Fin r) (Fin r) K'), O.comap σ = S ∧ T.Near N n d κ σ O T' B) → (∀ x : K, (∀ S ∈ P, x ∈ S) → S₀.valuation x = 1 → ∀ S ∈ P, S.valuation x = 1) → ∃ Φ : Matrix (Fin r) (Fin r) K, ∀ (K' : Type) [Field K'] (σ : K →+* K') (O : ValuationSubring K') (T' : Tab K' r) (B : Matrix (Fin r) (Fin r) K'), O.comap σ ∈ P → T.Near N n d κ σ O T' B → ∃ U : Matrix (Fin r) (Fin r) O, IsUnit U.det ∧ Φ.map σ = U.map O.subtype * B := by
  intro K _ r T N n d κ P S₀ hN hn hd hS₀ hF hP hU
  classical

  have hC : ∀ j x c, T.C (n ^ j) x c → S₀.valuation c = 1 → ∀ S ∈ P, S.valuation c = 1 := by
    intro j x c hc h1
    refine hU c (fun S hS => ?_) h1
    obtain ⟨K', _, σ, O, T', B, rfl, ⟨β, -, -, hβ, -⟩, -, -, hL, -⟩ := hP S hS
    exact hL j _ _ (hβ _ _ _ hc)

  have hI : ∀ (K' : Type) [Field K'] (σ : K →+* K') (O : ValuationSubring K') (T' : Tab K' r)
      (B : Matrix (Fin r) (Fin r) K'), O.comap σ ∈ P → T.Near N n d κ σ O T' B →
      ∀ j h l, h ∈ torsHs T S₀ (n ^ j) → T.Λ (n ^ j) h l → ∀ i, B.mulVec (σ ∘ l) i ∈ O := by
    rintro K' _ σ O T' B hO ⟨⟨β, -, -, hβ, hΛ⟩, -, -, -, hL, -⟩ j h l hh hl
    refine hL j (β h) _ ?_ (hΛ _ _ _ hl)
    have : torsHs T S₀ (n ^ j) ≤ (T'.Hs O (n ^ j)).comap β := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨x, c, hc, -, h1, rfl⟩
      exact Subgroup.subset_closure ⟨β x, σ c, hβ _ _ _ hc, (val_comap σ O c).1 (hC j x c hc h1 _ hO), map_pow _ _ _⟩
    exact this hh
  obtain ⟨K₀, _, σ₀, O₀, T₀, B₀, hO₀, hN₀⟩ := hP S₀ hS₀
  have hI₀ := hI K₀ σ₀ O₀ T₀ B₀ (hO₀ ▸ hS₀) hN₀
  obtain ⟨⟨β, hβo, hβE, hβC, hβΛ⟩, ⟨hqE, hqC⟩, hB₀, -, -, hprim, p₀, hp₀, hκ₀, hsp₀⟩ := hN₀
  have hH : ∀ j, T₀.Hs O₀ (n ^ j) ≤ (torsHs T S₀ (n ^ j)).map β := by
    intro j
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨x', c', hc', h1, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hβo _ x' (Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hn)) (hqC j _ _ hc').1
    obtain ⟨c, hc⟩ := hF.2.1 j x hx
    obtain rfl := (hqC j _ _ hc').2 _ (hβC _ _ _ hc)
    exact ⟨x ^ n ^ j, Subgroup.subset_closure ⟨x, c, hc, hx, hO₀ ▸ (val_comap σ₀ O₀ c).2 h1, rfl⟩, map_pow _ _ _⟩
  obtain ⟨f, hf⟩ := exists_det_unit (J := {l : Fin r → K // ∃ j h, h ∈ torsHs T S₀ (n ^ j) ∧ T.Λ (n ^ j) h l}) O₀
    (fun l => B₀.mulVec (σ₀ ∘ l.1)) (fun ⟨l, j, h, hh, hl⟩ => hI₀ j h l hh hl) (by
      intro a ha ha1
      obtain ⟨j, h', hh', hv⟩ := hprim a ha ha1
      obtain ⟨h, hh, rfl⟩ := hH j hh'
      obtain ⟨l, hl⟩ := hF.2.2 j h (torsHs_pow T S₀ _ hh)
      exact ⟨⟨l, j, h, hh, hl⟩, hv _ (hβΛ _ _ _ hl)⟩)
  obtain ⟨g, hg⟩ := exists_det_unit (J := {e : Fin r → K // ∃ x, T.E x e}) O₀
    (fun e j => Matrix.vecMul (σ₀ ∘ e.1) B₀⁻¹ j / p₀ j)
    (fun ⟨e, x, he⟩ => coord_mem O₀ hB₀ hsp₀ ⟨β x, hβE _ _ he⟩) (by
      intro a ha ha1
      obtain ⟨e', ⟨x', he'⟩, hv⟩ := coord_prim O₀ hB₀ hp₀ hsp₀ a ha ha1
      obtain ⟨x, hx, rfl⟩ := hβo _ x' hN (hqE _ _ he').1
      obtain ⟨e, he⟩ := hF.1 x hx
      obtain rfl := (hqE _ _ he').2 _ (hβE _ _ he)
      exact ⟨⟨e, x, he⟩, hv⟩)
  let M : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => (f j).1 i
  let Em : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => (g i).1 j
  have hM₀ : O₀.valuation (B₀ * M.map σ₀).det = 1 := by
    rw [← Matrix.det_transpose]
    exact hf

  have hval : ∀ (K' : Type) [Field K'] (σ : K →+* K') (O : ValuationSubring K') (B : Matrix (Fin r) (Fin r) K')
      (p : Fin r → K'), B.det ≠ 0 → (∀ i, p i ≠ 0) → O.valuation ((∏ i, p i) ^ d) = O.valuation (σ κ) →
      O.valuation (σ ((Em * M).det ^ d / κ)) =
        (O.valuation (Matrix.of fun i j => Matrix.vecMul (σ ∘ (g i).1) B⁻¹ j / p j).det *
          O.valuation (B * M.map σ).det) ^ d := by
    intro K' _ σ O B p hB hp hκ
    have h0 : O.valuation ((∏ i, p i) ^ d) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => hp i)
    rw [map_div₀, map_pow, RingHom.map_det, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      det_split B _ _ p hB hp, map_div₀, ← hκ, mul_pow, map_mul, mul_div_cancel_left₀ _ h0, map_pow, map_mul]
    rfl
  have hle : ∀ (K' : Type) [Field K'] (σ : K →+* K') (O : ValuationSubring K') (T' : Tab K' r)
      (B : Matrix (Fin r) (Fin r) K'), O.comap σ ∈ P → T.Near N n d κ σ O T' B →
      (∀ i j, (B * M.map σ) i j ∈ O) ∧ ∃ w, w ≤ 1 ∧
        O.valuation (σ ((Em * M).det ^ d / κ)) = (w * O.valuation (B * M.map σ).det) ^ d := by
    intro K' _ σ O T' B hO hN'
    refine ⟨fun i j => ?_, ?_⟩
    · obtain ⟨k, h, hh, hl⟩ := (f j).2
      exact hI K' σ O T' B hO hN' k h _ hh hl i
    · obtain ⟨⟨β', -, hE', -⟩, -, hB, -, -, -, p, hp, hκ, hsp⟩ := hN'
      refine ⟨_, det_mem O _ fun i j => ?_, hval K' σ O B p hB hp hκ⟩
      obtain ⟨x, hx⟩ := (g i).2
      exact coord_mem O hB hsp ⟨β' x, hE' _ _ hx⟩ j
  have hall := hU ((Em * M).det ^ d / κ) (fun S hS => by
      obtain ⟨K', _, σ, O, T', B, rfl, hN'⟩ := hP S hS
      obtain ⟨h1, w, hw, h2⟩ := hle K' σ O T' B hS hN'
      rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff, h2]
      exact pow_le_one' (mul_le_one' hw (det_mem O _ h1)) _) (by
      rw [← hO₀, val_comap, hval K₀ σ₀ O₀ B₀ p₀ hB₀ hp₀ hκ₀, hM₀, hg]
      simp)
  have hMdet : M.det ≠ 0 := by
    intro h0
    rw [Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0] at hM₀
    simp at hM₀
  refine ⟨M⁻¹, fun K' _ σ O T' B hO hN' => ?_⟩
  obtain ⟨h1, w, hw, h2⟩ := hle K' σ O T' B hO hN'
  rw [(val_comap σ O _).1 (hall _ hO)] at h2
  have h3 : O.valuation (B * M.map σ).det = 1 := by
    refine le_antisymm (det_mem O _ h1) (not_lt.1 fun hlt => ?_)
    exact (pow_lt_one' (lt_of_le_of_lt (mul_le_of_le_one_left' hw) hlt) (by omega : d ≠ 0)).ne' h2
  obtain ⟨A, hA⟩ := exists_lift O _ h1
  have hAu : IsUnit A.det := by
    rw [O.valuation_eq_one_iff, ← h3, ← hA]
    congr 1
    exact RingHom.map_det O.subtype A
  refine ⟨A⁻¹, Matrix.isUnit_nonsing_inv_det _ hAu, ?_⟩
  refine Matrix.left_inv_eq_left_inv (A := M.map σ) ?_ ?_
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hMdet), Matrix.map_one _ (map_zero σ) (map_one σ)]
  · rw [Matrix.mul_assoc, ← hA, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hAu,
      Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.OneBasis.Places
