-- Prove2me | solution 1 for GlobalTheory.SpanFrame.nonempty_coords_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:34:14.782147+00:00
-- url     : https://prove2.me/submissions/e0d37475-2782-4c6e-a688-a3bfbf97c999

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_eb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecScalOfIsPullSec
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNoCommonZero
import Definitions.hex_c9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyProjCoordsConvergentCoefficients
import Theorems.hex_97.hex_7a.Thm_GlobalTheory_SpanFrame_top_le_of_mem
import Theorems.hex_bc.hex_d5.Thm_GlobalTheory_SpanFrame_exists_lift
import Theorems.hex_3f.hex_67.Thm_GlobalTheory_AmpleSpan_embedsBy_powOver
import Theorems.hex_76.hex_92.Thm_GlobalTheory_AmpleSpan_existsUnique_secScal
import Theorems.hex_2e.hex_49.Thm_GlobalTheory_AmpleSpan_exists_isPullback_restrict
import Theorems.hex_1e.hex_d4.Thm_GlobalTheory_AmpleSpan_formEq_const
import Theorems.hex_f0.hex_c2.Thm_GlobalTheory_AmpleSpan_secScal_iff_sval
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_8a.hex_2b.Thm_GlobalTheory_SpanFrame_exists_no_common_zero
import Theorems.hex_01.hex_84.Thm_GlobalTheory_SpanFrame_exists_span_powOver
import Theorems.hex_2c.hex_12.Thm_GlobalTheory_SpanFrame_valR_of_secScal
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SpanFrame
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.AmpleSpan
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
namespace GlobalTheory.SpanFrame
theorem _root_.solution (hL : Out.Laws) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
    [StarRing (𝓞 E)] {D : Datum H} {l : Level H} {B : Type} [CommRing B] {bb : Base l B} {S : Scheme.{0}}
    [IsLocallyNoetherian S] {s : S ⟶ Sp B} (o : Obj D l bb s) {A : AnArc (𝓞 E)} {y : Sp ℂ⸨X⸩ ⟶ S}
    (Φ : GenPts A o.t y) (hA : AnFin A) (hΦ : Φ.Rational) (N : ℕ) [NeZero N] (hN : 4 ≤ N) {n : ℕ} {α : Fin n → A.X}
    {th : Fin n → (Fin A.gB → ℂ) → ℂ} (hth : ∀ i, th i ∈ A.Theta N (α i))
    (hli : LinearIndependent ℂ⸨X⸩ (fun i v => A.FSum N (α i) (th i) v))
    (hsp : ∀ α', ∀ th' ∈ A.Theta N α', ∃ r : Fin n → ℂ⸨X⸩, (∀ i T, r i ∈ Conv.halfRing T) ∧
      ∀ v, A.FSum N α' th' v = ∑ i, r i * A.FSum N (α i) (th i) v)
    (hrat : ∀ f : A.V → ℂ⸨X⸩, IsComb A N Set.univ f → (∀ v, f v ∈ Conv.convLaurent) →
      ∃ T : ℝ, IsComb A N (Conv.halfRing T) f ∧ ∀ v, f v ∈ Conv.halfRing T) : Nonempty (Coords Φ N) := by
  have hLB : o.t.PP.L.IsLB := o.t.PP.isLB
  have := o.proper
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤)
    (x := y (default : PrimeSpectrum ℂ⸨X⸩)) trivial
  have hy := top_le_of_mem y _ hyU
  have : IsAffine U := hU
  obtain ⟨m, b, hb⟩ := exists_span_powOver hL.secBaseChange (objPolAV o) (N := N) (by omega) hU
  have emb : EmbedsBy (o.t.G.hom ∣_ U) b :=
    embedsBy_powOver o.t.G (hL.ample S (objPolAV o) N hN).2 hU b
      (hb _ _ (𝟙 _) _ (𝟙 _) IsPullback.of_id_fst (Fin N) (fun _ => 1) _ (Category.id_comp _) (by simp) b
        fun i => (secScal_iff_sval hLB).2 fun Z r z J _ => by rw [Category.comp_id])
  obtain ⟨g, hg⟩ := exists_lift y hy
  obtain ⟨h, e, sq⟩ := exists_isPullback_restrict o.t.G (φ := pullback.fst o.t.G.hom y)
    (f' := pullback.snd o.t.G.hom y) (g := g) (by rw [hg]; exact IsPullback.of_hasPullback _ _)
  choose b' hb' _ using fun i => existsUnique_secScal hLB (φ := fun _ : Fin N => (o.t.G.hom ⁻¹ᵁ U).ι)
    (ε := fun _ => 1) (h := h) (formEq_const (K' := Fin 1) (ε' := fun _ => (N : ℤ)) e (by simp)) (b i)
  have span := hb _ _ h _ g sq (Fin 1) (fun _ => (N : ℤ)) _ e (by simp) b' hb'
  choose f hf hf' using fun i => Φ.span N (b' i)
  have hfib : ∀ v, fib (Φ.x v) ≫ pullback.fst o.t.G.hom y = (Φ.x v).left := fun v => pullback.lift_fst _ _ _
  have val : ∀ i v (x' : Sp ℂ⸨X⸩ ⟶ (o.t.G.hom ⁻¹ᵁ U).toScheme) (j : o.t.PP.L.ι),
      x' ≫ (o.t.G.hom ⁻¹ᵁ U).ι = (Φ.x v).left → ⊤ ≤ (Φ.x v).left ⁻¹ᵁ o.t.PP.L.U j →
      valR x' ((Out.powOver o.t.G o.t.PP.L U N).U (fun _ => j)) ((b i).f (fun _ => j)) = f i v * Φ.τ v j ^ N :=
    fun i v x' j hx hj => by
      obtain rfl : x' = fib (Φ.x v) ≫ h := by
        rw [← cancel_mono (o.t.G.hom ⁻¹ᵁ U).ι, Category.assoc, e, hfib, hx]
      rw [← hfib] at hj
      exact (valR_of_secScal e (hb' i) _ j hj).trans (hf' i v j hj)
  have chart : ∀ v, ∃ j, ⊤ ≤ (Φ.x v).left ⁻¹ᵁ o.t.PP.L.U j := fun v => by
    obtain ⟨j, hj⟩ := exists_chart hLB ((Φ.x v).left (default : PrimeSpectrum ℂ⸨X⸩))
    exact ⟨j, top_le_of_mem _ _ hj⟩
  have conv : ∀ i v, f i v ∈ Conv.convLaurent := fun i v => by
    obtain ⟨x₀, hx₀⟩ := hΦ.1 v
    obtain ⟨j, hj⟩ := chart v
    have down : ∀ V, ⊤ ≤ (Φ.x v).left ⁻¹ᵁ V → ⊤ ≤ x₀ ⁻¹ᵁ V := fun V hV => by
      rw [← hx₀] at hV
      exact top_le_of_mem x₀ _ (hV (x := (default : PrimeSpectrum ℂ⸨X⸩)) trivial)
    obtain ⟨x₁, rfl⟩ := exists_lift x₀ (down (o.t.G.hom ⁻¹ᵁ U) (by
      have w : (Φ.x v).left ≫ o.t.G.hom = y := Over.w (Φ.x v)
      rw [← Scheme.Hom.comp_preimage, w]
      exact hy))
    have h1 := val i v _ j ((Category.assoc _ _ _).trans hx₀) hj
    have hx₁ : ⊤ ≤ x₁ ⁻¹ᵁ (Out.powOver o.t.G o.t.PP.L U N).U (fun _ => j) :=
      fun p _ => Set.mem_iInter.2 fun _ => down _ hj (x := p) trivial
    replace h1 := (HolHom.valR_spMap _ x₁ _ hx₁ _).symm.trans h1
    have h2 : Φ.τ v j ^ N ≠ 0 := pow_ne_zero _ ((Φ.frm v).1 j hj).ne_zero
    rw [← div_eq_iff h2] at h1
    rw [← h1]
    exact div_mem (Subtype.prop _) (pow_mem (hΦ.2 v j hj) _)
  obtain ⟨T, hm, hc, hz⟩ := exists_no_common_zero hA (by omega) hth hli hsp f (fun i => hrat _ (hf i) (conv i))
    fun β t ht => by
      obtain ⟨c, hc⟩ := span (Φ.sig N β t)
      refine ⟨fun i => valR (𝟙 _) ⊤ (c i), fun v => ?_⟩
      obtain ⟨j, hj⟩ := chart v
      have h2 : Φ.τ v j ^ N ≠ 0 := pow_ne_zero _ ((Φ.frm v).1 j hj).ne_zero
      rw [← hfib] at hj
      have hw : ⊤ ≤ fib (Φ.x v) ⁻¹ᵁ LB.wchart o.t.PP.L (fun _ : Fin 1 => pullback.fst o.t.G.hom y) (fun _ => j) :=
        fun z hz => Set.mem_iInter.2 fun _ => hj hz
      refine mul_right_cancel₀ h2 ((Φ.val N β t ht v j hj).symm.trans ?_)
      refine (congrArg (valR (fib (Φ.x v)) _) (hc fun _ => j)).trans ((HolHom.valR_eq _ _ hw _).trans ?_)
      rw [Finset.sum_mul]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans ?_)
      rw [_root_.mul_assoc, ← hf' i v j hj]
      refine congrArg₂ (· * ·) ?_ (HolHom.valR_eq _ _ hw _).symm
      refine (HolHom.valR_eq _ _ hw _).symm.trans ((HolHom.valR_appLE _ _ ⊤ _ le_top _ hw).trans ?_)
      rw [fib, pullback.lift_snd]
  exact ⟨⟨T, U, hU, hy, m, b, emb, fun i v => ⟨f i v, hm i v⟩, hc, val, hz⟩⟩
end GlobalTheory.SpanFrame
