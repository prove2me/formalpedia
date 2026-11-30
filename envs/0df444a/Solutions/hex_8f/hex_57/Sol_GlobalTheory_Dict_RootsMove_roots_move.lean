-- Prove2me | solution 1 for GlobalTheory.Dict.RootsMove.roots_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:34:04.559265+00:00
-- url     : https://prove2.me/submissions/e9c54263-7aa1-4f5e-a451-14274c0e4698

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_fe.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootsLevelPointsSameVacuumTranslates
import Theorems.hex_a5.hex_8a.Thm_GlobalTheory_Dict_RootsMove_int_of_coprime
import Theorems.hex_15.hex_21.Thm_GlobalTheory_Dict_RootsMove_sumEF_smul
import Theorems.hex_5f.hex_a5.Thm_GlobalTheory_Dict_RootsMove_heisG_add_two
import Theorems.hex_d1.hex_a6.Thm_GlobalTheory_Dict_RootsMove_mul_mem_tens
import Theorems.hex_1e.hex_8d.Thm_P2M_GlobalTheory_Dict_RootsMove_smul_mem_tens__e6028468f751
import Theorems.hex_9f.hex_a3.Thm_GlobalTheory_Dict_RootsMove_exists_levPerm
import Theorems.hex_95.hex_6d.Thm_GlobalTheory_Dict_RootsMove_exists_pow
import Theorems.hex_13.hex_0c.Thm_GlobalTheory_Dict_RootsMove_ef_int
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_1a.hex_c2.Thm_GlobalTheory_SW_TensLat_EF_swap
import Theorems.hex_e1.hex_d1.Thm_GlobalTheory_SW_TensLat_mem_tens_stdL
import Theorems.hex_5e.hex_a7.Thm_GlobalTheory_SW_TensLat_tens_selfDual
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_e8.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantConjugateTransfer_cs
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
namespace GlobalTheory.Dict.RootsMove
section Abstract
variable {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] {n : ℕ}
end Abstract
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
private theorem mem_of_natCast_smul_mem_of_coprime {F V : Type} [Field F] [AddCommGroup V] [Module F V] (G : AddSubgroup V) {p q : ℕ}
    (hpq : p.Coprime q) {v : V} (hp : (p : F) • v ∈ G) (hq : (q : F) • v ∈ G) : v ∈ G := by
  have h := Nat.gcd_eq_gcd_ab p q
  rw [hpq.gcd_eq_one] at h
  have h2 : ((Nat.gcdA p q : ℤ) : F) * p + ((Nat.gcdB p q : ℤ) : F) * q = 1 := by
    have := congrArg (fun z : ℤ => (z : F)) h
    push_cast at this
    linear_combination -this
  have hv : v = Nat.gcdA p q • ((p : F) • v) + Nat.gcdB p q • ((q : F) • v) := by
    rw [← Int.cast_smul_eq_zsmul F, ← Int.cast_smul_eq_zsmul F, smul_smul, smul_smul, ← add_smul, h2,
      one_smul]
  rw [hv]
  exact add_mem (AddSubgroup.zsmul_mem _ hp _) (AddSubgroup.zsmul_mem _ hq _)
private theorem mem_mul_smul_of_mem_smul_of_sup_eq_top {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {I J : Ideal R}
    {P : Submodule R V} (hIJ : I ⊔ J = ⊤) {x : V} (hI : x ∈ I • P) (hJ : x ∈ J • P) :
    x ∈ (I * J) • P := by
  have h1 : (1 : R) ∈ I ⊔ J := by
    rw [hIJ]
    exact Submodule.mem_top
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp h1
  have hx : x = i • x + j • x := by rw [← add_smul, hij, one_smul]
  rw [hx]
  refine add_mem ?_ ?_
  · rw [Submodule.mul_smul]
    exact Submodule.smul_mem_smul hi hJ
  · rw [_root_.mul_comm, Submodule.mul_smul]
    exact Submodule.smul_mem_smul hj hI
private theorem map_mul_row_mem_of_rows_mem {F : Type} [Field F] [NumberField F] {m s : ℕ} {L : Submodule (𝓞 F) (Fin s → F)}
    (B : Matrix (Fin m) (Fin m) (𝓞 F)) (W : Matrix (Fin m) (Fin s) F) (hW : ∀ i, W i ∈ L) (i : Fin m) :
    (B.map (algebraMap (𝓞 F) F) * W) i ∈ L := by
  have e : (B.map (algebraMap (𝓞 F) F) * W) i = ∑ j, B i j • W j := by
    funext c
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply, Algebra.smul_def]
  rw [e]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hW j)
private theorem natCast_smul_mem_of_span_smul_stdLat_le {F : Type} [Field F] [NumberField F] {m N : ℕ} {Λ : Lt F m}
    (hle : Ideal.span {(N : 𝓞 F)} • stdLat F m ≤ (⟨Λ⟩ : GenLat F m).Ln) :
    ∀ v ∈ stdL F m, (N : F) • v ∈ Λ := by
  intro v hv
  have hv' : v ∈ stdLat F m := by
    refine Submodule.span_le.mpr ?_ hv
    rintro _ ⟨j, rfl⟩
    refine Submodule.mem_pi.mpr fun i _ => ?_
    rw [Submodule.mem_one]
    by_cases hij : i = j
    · subst hij
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hij]⟩
  have h1 := hle (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self (N : 𝓞 F)) hv')
  have h2 : (N : 𝓞 F) • v = (N : F) • v := by
    rw [← algebraMap_smul F (N : 𝓞 F) v, map_natCast]
  rw [← h2]
  exact h1.1
private theorem matrix_mul_row_eq_sum_smul {F : Type} [Field F] {m s : ℕ} (A : Matrix (Fin m) (Fin m) F)
    (Z : Matrix (Fin m) (Fin s) F) (i : Fin m) :
    (A * Z) i = ∑ j, A i j • Z j := by
  funext c
  simp [Matrix.mul_apply, Finset.sum_apply]
end GlobalTheory.Dict.RootsMove
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.RootsMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n g : ℕ} {H : Host E} {Dw : Datum H}
  {l : Geo.Tor.Level H} {X : Data E r} {L : Lt E r}
namespace GlobalTheory.Dict.RootsMove
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Geo.Tor.Level H) (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (n : ℕ), IsSympl X bas → Even n → ∀ L : Lt E r, SelfD X L → ∀ mk : Dw.La →ₗ[𝓞 E] (Fin r → E), IsMark l L mk → ∀ h : Matrix (Fin n) (Fin n) E, ccT h * h = 1 → ∀ Λ ∈ Vset E n l.M, ∀ Λ' ∈ Vset E n l.M, Moves h Λ Λ' → ∀ N N' : ℕ, (⟨Λ⟩ : GenLat E n).LevOK N l.M → (⟨Λ'⟩ : GenLat E n).LevOK N' l.M → ∀ Y Y' : (Fin n → LevQ Dw l) → Matrix (Fin n) (Fin r) E, IsRoots l L mk N Y → IsRoots l L mk N' Y' → (∃ e : (Fin n → LevQ Dw l) ≃ (Fin n → LevQ Dw l), ∀ q, LevMoves h q (e q)) ∧ ∀ q q', LevMoves h q q' → ∀ u : TF n g, IsVac X bas (H.w0 : E) (tens Λ' L) u → heisG X bas (Y' q') u = heisG X bas (h * Y q) u := by
  intro E _ _ _ H Dw l r X g bas n hs _ L hL mk hmk h hu Λ hΛ Λ' hΛ' hh N N' hN hN' Y Y' hY hY'
  refine ⟨exists_levPerm (Dw := Dw) hΛ hΛ' hu hh, ?_⟩
  intro q q' hmv u hvac
  obtain ⟨k1, g1, hk1, hg1, hq⟩ := hmv
  have cs : ∀ (x : 𝓞 E) (v : Fin r → E), x • v = (x : E) • v := fun x v => (algebraMap_smul E x v).symm
  have hM0 : (l.M : E) ≠ 0 := by
    have h3 := l.three_le
    exact_mod_cast (show l.M ≠ 0 by omega)
  have hMc : ((l.M : 𝓞 E) : E) = (l.M : E) := map_natCast (algebraMap (𝓞 E) E) l.M
  have hk1c : ((k1 : 𝓞 E) : E) = (k1 : E) := map_natCast (algebraMap (𝓞 E) E) k1
  have hMb : (l.M : 𝓞 E) ∈ l.Mb := by
    have : (l.M : 𝓞 E) ∈ l.Mb * l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
      rw [l.prod]
      exact Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_inf (I := l.Mb) (J := l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E)) this).1
  have h1top : (1 : 𝓞 E) ∈ l.Mb ⊔ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) := by
    rw [l.coprime]
    exact Submodule.mem_top
  obtain ⟨s0, hs0, t0, ht0, hst⟩ := Submodule.mem_sup.mp h1top
  obtain ⟨j1, hj1⟩ := exists_pow hY q
  obtain ⟨j2, hj2⟩ := exists_pow hY' q'
  obtain ⟨U1, hU1L, hU1⟩ := hj1 (max j1 j2) (le_max_left _ _) s0 hs0
  obtain ⟨U2, hU2L, hU2⟩ := hj2 (max j1 j2) (le_max_right _ _) s0 hs0
  obtain ⟨V1, hV1L, hV1⟩ := hj1 (max j1 j2) (le_max_left _ _) _ hMb
  obtain ⟨V2, hV2L, hV2⟩ := hj2 (max j1 j2) (le_max_right _ _) _ hMb
  rw [hMc] at hV1 hV2
  obtain ⟨J, hJ⟩ : ∃ J, J = max j1 j2 := ⟨_, rfl⟩
  rw [← hJ] at hU1 hU2 hV1 hV2
  have h1s : 1 - s0 ^ J ∈ Mfr l := by
    have hd := sub_dvd_pow_sub_pow (1 : 𝓞 E) s0 J
    rw [one_pow] at hd
    obtain ⟨c, hc⟩ := hd
    rw [hc]
    have : 1 - s0 = t0 := by rw [← hst]; ring
    rw [this]
    exact Ideal.mul_mem_right c _ ht0
  obtain ⟨-, ⟨n1, hn1⟩, hNle⟩ := hN
  obtain ⟨-, ⟨n2, hn2⟩, hN'le⟩ := hN'
  have hM2 : Nat.Coprime l.M 2 := by
    have ho := l.odd
    rw [Nat.odd_iff] at ho
    exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega))
  obtain ⟨t, -, htc, -, ht2⟩ := hΛ'.2.2

  have hrep : ∀ j, ∃ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), Submodule.Quotient.mk a = q j ∧
      Y q j - ((l.M : E)⁻¹) • mk a ∈ L := fun j => (hY q j).1
  choose A hAm hAq hAL using hrep
  have hrep' : ∀ j, ∃ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), Submodule.Quotient.mk a = q' j ∧
      Y' q' j - ((l.M : E)⁻¹) • mk a ∈ L := fun j => (hY' q' j).1
  choose A' hA'm hA'q hA'L using hrep'
  have hC : ∀ i, ∃ Ci : Dw.La, (l.M : 𝓞 E) • Ci = (k1 : 𝓞 E) • A' i - ∑ j, g1 i j • A j := by
    intro i
    have hxb : (k1 : 𝓞 E) • A' i - ∑ j, g1 i j • A j ∈ l.Mb • (⊤ : Submodule (𝓞 E) Dw.La) := by
      have h0 : (l.Mb • (⊤ : Submodule (𝓞 E) Dw.La)).mkQ ((k1 : 𝓞 E) • A' i - ∑ j, g1 i j • A j) = 0 := by
        simp only [map_sub, map_smul, map_sum, Submodule.mkQ_apply, hAq, hA'q]
        rw [hq i, sub_self]
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    have hxf : (k1 : 𝓞 E) • A' i - ∑ j, g1 i j • A j ∈
        l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La) :=
      sub_mem (Submodule.smul_mem _ _ (hA'm i)) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hAm j))
    have hx := mem_mul_smul_of_mem_smul_of_sup_eq_top l.coprime hxb hxf
    rw [l.prod, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨Ci, -, hCi⟩ := hx
    exact ⟨Ci, hCi⟩
  choose C hC using hC
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin r) E, D = Y' q' - h * Y q := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Matrix (Fin n) (Fin r) E, W = (k1 : E) • D := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Matrix (Fin n) (Fin r) E, d = (2 : E)⁻¹ • D := ⟨_, rfl⟩
  have hWi : ∀ i, W i = (k1 : E) • Y' q' i - ∑ j, (g1 i j : E) • Y q j := by
    intro i
    rw [hW, hD]
    show (k1 : E) • (Y' q' i - (h * Y q) i) = _
    rw [matrix_mul_row_eq_sum_smul, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, hg1]
  have hWL : ∀ i, W i ∈ L := by
    intro i
    have hCE : (l.M : E) • mk (C i) = (k1 : E) • mk (A' i) - ∑ j, (g1 i j : E) • mk (A j) := by
      have := congrArg mk (hC i)
      simp only [map_sub, map_sum, LinearMap.map_smul, cs, hMc, hk1c] at this
      exact this
    have hmkC : mk (C i) = (l.M : E)⁻¹ • ((k1 : E) • mk (A' i) - ∑ j, (g1 i j : E) • mk (A j)) := by
      rw [← hCE, smul_smul, inv_mul_cancel₀ hM0, one_smul]
    have hsplit : W i = mk (C i) + ((k1 : E) • (Y' q' i - (l.M : E)⁻¹ • mk (A' i)) -
        ∑ j, (g1 i j : E) • (Y q j - (l.M : E)⁻¹ • mk (A j))) := by
      rw [hWi, hmkC]
      simp only [smul_sub, Finset.smul_sum, Finset.sum_sub_distrib, smul_comm ((l.M : E)⁻¹)]
      abel
    rw [hsplit]
    refine add_mem (hmk.mem _) (sub_mem ?_ (Submodule.sum_mem _ fun j _ => ?_))
    · rw [Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_of_tower_mem _ k1 (hA'L i)
    · rw [← cs]
      exact Submodule.smul_mem _ _ (hAL j)
  have hg : g1.map (algebraMap (𝓞 E) E) = (k1 : E) • h := by
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← hg1]
  obtain ⟨Um, hUm⟩ : ∃ Um : Matrix (Fin n) (Fin r) E, Um = ((2 * n2 * k1 : ℕ) : E) • U2 -
      ((2 * n1 : ℕ) : E) • (g1.map (algebraMap (𝓞 E) E) * U1) := ⟨_, rfl⟩
  have hUmL : ∀ i, Um i ∈ L := by
    intro i
    rw [hUm]
    show ((2 * n2 * k1 : ℕ) : E) • U2 i - ((2 * n1 : ℕ) : E) • (g1.map (algebraMap (𝓞 E) E) * U1) i ∈ L
    refine sub_mem ?_ ?_
    · rw [Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_of_tower_mem _ _ (hU2L i)
    · rw [Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_of_tower_mem _ _ (map_mul_row_mem_of_rows_mem g1 U1 hU1L i)
  have hsW : ((s0 : E) ^ J) • W = (l.M : E) • Um := by
    rw [hUm, hg, Matrix.smul_mul, hW, hD, smul_comm, smul_sub, ← Matrix.mul_smul, hU1, hU2, Matrix.mul_smul,
      hn1, hn2]
    push_cast
    module
  have hsd : ∀ i, (((s0 ^ J : 𝓞 E)) : E) • W i = (l.M : E) • Um i := by
    intro i
    have := congrFun hsW i
    have e : ((s0 ^ J : 𝓞 E) : E) = (s0 : E) ^ J := map_pow (algebraMap (𝓞 E) E) s0 J
    rw [e]
    exact this

  have addL : ∀ v v' z, EF X (v + v') z = EF X v z + EF X v' z := fun v v' z => by
    change EFBil X (v + v') z = EFBil X v z + EFBil X v' z
    rw [LinearMap.map_add₂]
  have hEF0 : ∀ v : Fin r → E, EF X v v = 0 := fun v => by
    have := TensLat.EF_swap X v v
    linarith
  have hYd : Y' q' = h * Y q + ((2 : ℕ) : E) • d := by
    rw [hd, smul_smul, Nat.cast_two, mul_inv_cancel₀ two_ne_zero, one_smul, hD, add_sub_cancel]

  have hN'V2 : (N' : E) • V2 ∈ tens Λ' L :=
    smul_mem_tens' (natCast_smul_mem_of_span_smul_stdLat_le hN'le) ((TensLat.mem_tens_stdL L V2).mpr hV2L)
  have hNV1 : (N : E) • (h * V1) ∈ tens Λ' L := by
    rw [← Matrix.mul_smul]
    exact mul_mem_tens (fun v hv => (hh v).mp hv)
      (smul_mem_tens' (natCast_smul_mem_of_span_smul_stdLat_le hNle) ((TensLat.mem_tens_stdL L V1).mpr hV1L))
  have hdmem : d ∈ tens Λ' L := by
    refine mem_of_natCast_smul_mem_of_coprime (F := E) (tens Λ' L) (p := l.M ^ J) (q := 2 * k1 * t)
      (Nat.Coprime.pow_left J (Nat.Coprime.mul_right (Nat.Coprime.mul_right hM2 hk1.symm) htc.symm)) ?_ ?_
    · have e : ((l.M ^ J : ℕ) : E) • d = (N' : E) • V2 - (N : E) • (h * V1) := by
        rw [hd, hD, smul_comm, smul_sub, ← Matrix.mul_smul, Nat.cast_pow, hV1, hV2, Matrix.mul_smul]
        push_cast
        module
      rw [e]
      exact sub_mem hN'V2 hNV1
    · have e : ((2 * k1 * t : ℕ) : E) • d = (t : E) • W := by
        rw [hd, hW, smul_smul, smul_smul]
        congr 1
        push_cast
        field_simp
      rw [e]
      exact smul_mem_tens' ht2 ((TensLat.mem_tens_stdL L W).mpr hWL)

  have hXeq : ∑ k, EF X ((h * Y q) k) (d k) = ∑ k, EF X (Y' q' k) (d k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hYd]
    show EF X ((h * Y q) k) (d k) = EF X ((h * Y q) k + ((2 : ℕ) : E) • d k) (d k)
    rw [addL, Nat.cast_two, two_smul, addL, hEF0]
    ring
  have hXa : ∃ z : ℤ, ((l.M ^ J : ℕ) : ℚ) * ∑ k, EF X (Y' q' k) (d k) = z := by
    obtain ⟨m, hm⟩ := (TensLat.tens_selfDual hΛ' hL _).mp hN'V2 d hdmem
    refine ⟨2 * m, ?_⟩
    have e1 := sumEF_smul (X := X) (l.M ^ J) 1 (Y' q') d
    have e2 := sumEF_smul (X := X) 2 1 ((N' : E) • V2) d
    have hMV : ((l.M ^ J : ℕ) : E) • Y' q' = ((2 : ℕ) : E) • ((N' : E) • V2) := by
      rw [Nat.cast_pow, hV2, smul_smul]
      congr 1
      push_cast
      ring
    rw [hMV] at e1
    simp only [Nat.cast_one, one_smul, _root_.mul_one] at e1 e2
    rw [hm] at e2
    rw [← e1, e2]
    push_cast
    ring
  have hXb : ∃ z : ℤ, ((2 * k1 : ℕ) : ℚ) * ∑ k, EF X (Y' q' k) (d k) = z := by
    have e3 := sumEF_smul (X := X) 1 (2 * k1) (Y' q') d
    have e4 : ((2 * k1 : ℕ) : E) • d = W := by
      rw [hd, hW, smul_smul]
      congr 1
      push_cast
      field_simp
    rw [e4] at e3
    simp only [Nat.cast_one, one_smul, _root_.one_mul] at e3
    have hz : ∀ i, ∃ z : ℤ, EF X (Y' q' i) (W i) = z := fun i =>
      ef_int hL hmk.mem (hA'm i) (hA'L i) (hWL i) (hUmL i) h1s (hsd i)
    choose z hz using hz
    refine ⟨∑ i, z i, ?_⟩
    rw [← e3]
    push_cast
    exact Finset.sum_congr rfl fun i _ => hz i
  obtain ⟨za, hza⟩ := hXa
  obtain ⟨zb, hzb⟩ := hXb
  obtain ⟨c, hc⟩ := int_of_coprime
    (Nat.Coprime.pow_left J (Nat.Coprime.mul_right hM2 hk1.symm)) hza hzb
  have hcX : ∑ k, EF X ((h * Y q) k) (d k) = c := by rw [hXeq, hc]
  have hmain := heisG_add_two hs hL hΛ' (NumberField.RingOfIntegers.isIntegral_coe H.w0) hvac (h * Y q) hdmem hcX
  rw [hYd]
  exact hmain
end GlobalTheory.Dict.RootsMove
