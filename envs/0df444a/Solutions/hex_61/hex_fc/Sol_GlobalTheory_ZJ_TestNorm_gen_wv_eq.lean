-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.gen_wv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:44:09.658081+00:00
-- url     : https://prove2.me/submissions/198d7bab-01a1-4576-bf8e-9fb1bc4801b5

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
import Theorems.hex_51.hex_3a.Thm_GlobalTheory_ZJ_TestNorm_wg_trans
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_5b.hex_d0.Thm_GlobalTheory_ZJ_TestNorm_un_eq_of_fine_charts
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K]
  [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.ZJ.TestNorm
theorem _root_.solution (hM : M.IsLB) (hL : L.IsLB) {w : LB.Iso (L.pull φ) (M.pull j)} (hw : w.IsGen)
    {Y YK B : Scheme.{0}} {f : Y ⟶ Sp V} [Smooth f] [GeometricallyIntegral f] {i : YK ⟶ Y} {fK : YK ⟶ Sp K}
    (hK : IsPullback i fK f (spMap (algebraMap V K))) (e : Sp V ⟶ Y) (he : e ≫ f = 𝟙 _)
    {I : Type} [Fintype I] (α : I → (Y ⟶ H)) (ψ : I → (YK ⟶ HK)) (β : I → (B ⟶ A)) (Φ : YK ⟶ B)
    (h₁ : ∀ k, ψ k ≫ j = i ≫ α k) (h₂ : ∀ k, ψ k ≫ φ = Φ ≫ β k) {ε : I → ℤ} {t : LB.Gen (LB.LinComb L β ε)}
    (ht : t.IsGen) {c c' : Sp (OO p) ⟶ Y} {q q' : Sp (PadicAlgCl p) ⟶ YK} (hc : q ≫ i = gPt p ≫ c)
    (hc' : q' ≫ i = gPt p ≫ c') (h : c ≫ f = c' ≫ f) {a a' : I → M.ι} {b b' : I → L.ι}
    (ha : ∀ k, (c ≫ α k) (cPt p) ∈ M.U (a k)) (ha' : ∀ k, (c' ≫ α k) (cPt p) ∈ M.U (a' k))
    (hb : ∀ k, ((q ≫ Φ) ≫ β k) (z₀ p) ∈ L.U (b k)) (hb' : ∀ k, ((q' ≫ Φ) ≫ β k) (z₀ p) ∈ L.U (b' k)) :
    un p (gm (q ≫ Φ) (z₀ p) (LB.wchart L β b) (t.s b)) * ∏ k, wv w (q ≫ ψ k) (a k) (b k) ^ ε k =
      un p (gm (q' ≫ Φ) (z₀ p) (LB.wchart L β b') (t.s b')) * ∏ k, wv w (q' ≫ ψ k) (a' k) (b' k) ^ ε k := by
  let D := LB.div (M.pull j) (L.pull φ)
  let s : (I → M.ι) → (I → L.ι) → I → D.ι := fun a b k => (fun _ => a k, fun _ => b k)
  have p₁ : ∀ k x, j (ψ k x) = α k (i x) := fun k x => congrArg (fun g => g x) (h₁ k)
  have p₂ : ∀ k x, φ (ψ k x) = β k (Φ x) := fun k x => congrArg (fun g => g x) (h₂ k)
  have mem : ∀ a b x, x ∈ LB.wchart D ψ (s a b) ↔
      (∀ k, α k (i x) ∈ M.U (a k)) ∧ ∀ k, β k (Φ x) ∈ L.U (b k) := fun a b x => by
    refine Set.mem_iInter.trans (Iff.trans (forall_congr' fun k => ?_) forall_and)
    rw [← p₁, ← p₂]
    exact and_congr mem_pull mem_pull
  have le : ∀ a b, LB.wchart D ψ (s a b) ≤ Φ ⁻¹ᵁ LB.wchart L β b := fun a b x hx =>
    Set.mem_iInter.2 ((mem a b x).1 hx).2
  let r : ∀ a b, Γ(YK, LB.wchart D ψ (s a b))ˣ := fun a b => res (le a b) (pullU Φ _ (t.s b)) *
    ∏ k, res (LB.wchart_le D ψ (s a b) k) (pullU (ψ k) _ (w.s (s a b k))) ^ ε k
  have v : ∀ (Z : Scheme.{0}) (u : Z ⟶ YK) (z : Z) a b, u z ∈ LB.wchart D ψ (s a b) →
      gm u z _ (r a b) = gm (u ≫ Φ) z (LB.wchart L β b) (t.s b) * ∏ k, wg w (u ≫ ψ k) z (a k) (b k) ^ ε k :=
    fun Z u z a b hz => (map_mul _ _ _).trans (congrArg₂ (· * ·)
      ((gm_res u z _ hz _).trans (gm_pull u Φ z _ (le a b hz) _))
      ((map_prod _ _ _).trans (Finset.prod_congr rfl fun k _ => (map_zpow _ _ _).trans (congrArg (· ^ ε k)
        ((gm_res u z _ hz _).trans (gm_pull u (ψ k) z _ (LB.wchart_le D ψ (s a b) k hz) _))))))
  have m : ∀ {c : Sp (OO p) ⟶ Y} {q : Sp (PadicAlgCl p) ⟶ YK}, q ≫ i = gPt p ≫ c → ∀ {a b},
      (∀ k, (c ≫ α k) (cPt p) ∈ M.U (a k)) → (∀ k, ((q ≫ Φ) ≫ β k) (z₀ p) ∈ L.U (b k)) →
      q (z₀ p) ∈ LB.wchart D ψ (s a b) := fun {c q} hc {a b} ha hb => (mem a b _).2 ⟨fun k => by
    show ((q ≫ i) ≫ α k) _ ∈ M.U (a k)
    rw [hc, Category.assoc]
    exact gen_mem _ (ha k), hb⟩
  have key := un_eq_of_fine_charts hK e he (LB.wchart M α) (LB.LinComb M α ε).g (fun a b => LB.wchart D ψ (s a b)) r
    (fun x => by
      choose a ha using fun k => exists_chart hM (α k x)
      exact ⟨a, Set.mem_iInter.2 ha⟩)
    (fun a x => by
      choose b hb using fun k => exists_chart hL (β k (Φ x))
      exact ⟨fun h => ⟨b, (mem a b x).2 ⟨Set.mem_iInter.1 h, hb⟩⟩,
        fun ⟨b, h⟩ => Set.mem_iInter.2 ((mem a b x).1 h).1⟩)
    (fun a b a' b' x hx hx' => by
      obtain ⟨m₁, m₂⟩ := (mem a b x).1 hx
      obtain ⟨m₁', m₂'⟩ := (mem a' b' x).1 hx'
      rw [v _ (𝟙 YK) x a b hx, v _ (𝟙 YK) x a' b' hx', Category.id_comp,
        gen_trans ht Φ x (Set.mem_iInter.2 m₂) (Set.mem_iInter.2 m₂')]
      erw [gm_linComb M α ε i x a a' (Set.mem_iInter.2 m₁) (Set.mem_iInter.2 m₁')]
      rw [trF, mul_left_comm, _root_.mul_assoc, mul_left_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine congrArg (_ * ·) (Finset.prod_congr rfl fun k _ => ?_)
      rw [← mul_zpow, ← mul_zpow, Category.id_comp, wg_trans hw (ψ k) x (a := a k) (a' := a' k) (b := b k) (b' := b' k)
        (by rw [p₁]; exact m₁ k) (by rw [p₁]; exact m₁' k) (by rw [p₂]; exact m₂ k) (by rw [p₂]; exact m₂' k),
        h₁, h₂, _root_.mul_assoc, mul_left_comm, mul_inv_cancel_left])
    hc hc' h (Set.mem_iInter.2 ha) (Set.mem_iInter.2 ha') (m hc ha hb) (m hc' ha' hb')
  rw [v _ _ _ _ _ (m hc ha hb), v _ _ _ _ _ (m hc' ha' hb')] at key
  simpa only [map_mul, map_prod, map_zpow, wv] using key
end GlobalTheory.ZJ.TestNorm
