-- Prove2me | solution 1 for GlobalTheory.ZM.SiegClause.exists_siegData_finite_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:30:34.460487+00:00
-- url     : https://prove2.me/submissions/db96b8f6-347f-4edc-93e0-92ea45751fb5

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ed.hex_22.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LbIsoLinComb
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_bf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClassifyingFiniteUnramified
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegDataFiniteUnramified
import Theorems.hex_15.hex_1a.Thm_GlobalTheory_SiegelClassify_exists_classifying_finite_unramified
import Theorems.hex_a2.hex_6b.Thm_GlobalTheory_ZM_SiegClause_eq_of_basis
import Theorems.hex_4b.hex_e8.Thm_GlobalTheory_ZM_SiegClause_lbIso_lam_pull
import Theorems.hex_fc.hex_78.Thm_GlobalTheory_ZM_SiegClause_lbIso_pull_pull
import Theorems.hex_02.hex_7e.Thm_GlobalTheory_ZM_SiegClause_mul_of_isGrpPullback
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.SiegClause
theorem solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ lev : D.La → (𝟙_ (Over X) ⟶ τ.G), LevUnder D a bas t τ lev → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X) (tT : SAB H T) (ν : SABMap tT τ f) (levT : D.La → (𝟙_ (Over T) ⟶ tT.G)), IsPullback f sT s (spMap bb) → (∀ x, (levT x).left ≫ ν.φ = f ≫ (lev x).left) → ∃ u : T ⟶ pullback Ag.s (spMap z), GlobalTheory.Models.SiegData sT tT levT Ag z bas' u ∧ IsFinite u ∧ FormallyUnramified u := by
  intro hL hL2 hTh E _ _ _ H D g J _ a w w' bas hpq hbas hw hw' hcl k o _ b em ρ hodd h3 hsq hρ hζ hAr X s t τ hrep hpel
    p Ag hp hkp hS bas' hbas' lev hlev O _ i z bb hi hz hbb T sT f tT ν levT hpb hlevT
  obtain ⟨t', ht'⟩ := GlobalTheory.tObj_pull o g k J b X T s (sT ≫ spMap bb) f t hpb.w
  obtain ⟨c, u, hc, hu, hpbS, hfin, hunr⟩ := GlobalTheory.SiegelClassify.exists_classifying_finite_unramified hL hL2 hTh E H D g J a w w' bas hpq hbas hw hw' hcl k o b em ρ
    hodd h3 hsq hρ hζ hAr X s t τ hrep hpel p Ag hp hkp hS bas' hbas' O i z bb hi hz hbb T sT f hpb t' ht'
  refine ⟨u, ?_, hfin, hunr⟩
  obtain ⟨ψ, hψ, hψL, hψp, -⟩ := ht'
  obtain ⟨φ₀, hφ₀, hφL, -, hadd, hφp⟩ := hlev
  letI := t'.ab.comm
  obtain ⟨χ, hχ, hχL, hχp⟩ := hc
  have hcart : IsGrpPullback tT.G t.A f (ν.φ ≫ φ₀.hom.left) :=
    (ν.cart.comp (isGrpPullback_of_iso φ₀)).congr (Category.comp_id _) rfl
  obtain ⟨e, he, hee⟩ := grpPullback_iso hψ hcart
  have hν : LBIso tT.PP.L (τ.PP.L.pull ν.φ) := ν.lin.imp fun _ h => h.1
  have h₁ : LBIso tT.PP.L (t.L.pull (ν.φ ≫ φ₀.hom.left)) :=
    LBIso.trans tT.PP.isLB (pull_isLB τ.PP.isLB _) (pull_isLB t.isLB _) hν (lbIso_pull_pull hφL _)
  have h₂ : LBIso t'.L (tT.PP.L.pull e.hom.left) := by
    have := lbIso_pull_pull h₁ e.hom.left
    rw [hee] at this
    exact LBIso.trans t'.isLB (pull_isLB t.isLB _) (pull_isLB tT.PP.isLB _) hψL this.symm
  have h₃ := lbIso_pull_pull (lbIso_lam_pull e.hom t'.isLB tT.PP.isLB h₂) (χ.hom ⊗ₘ χ.hom).left
  have hm : IsMonHom (χ ≪≫ e).hom := inferInstanceAs (IsMonHom (χ.hom ≫ e.hom))
  have haddT : ∀ x y, levT (x + y) = levT x * levT y := fun x y =>
    mul_of_isGrpPullback ν.cart _ _ _ (lev x) (lev y) (hlevT x) (hlevT y) (by rw [← hadd]; exact hlevT _)
  have key : (fun x => c.lev (bas'.symm x) ≫ χ.hom ≫ e.hom) = levT := by
    refine eq_of_basis bas _ _ (fun x y => ?_) haddT fun j => ?_
    · rw [map_add, c.lev_add, MonObj.mul_comp]
    · refine Over.OverMorphism.ext (hcart.1.hom_ext ?_ (by rw [Over.w, Over.w]))
      have q₁ : (levT (bas (Pi.single j 1))).left ≫ ν.φ ≫ φ₀.hom.left = f ≫ (t.pt j).left :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ₀.hom.left) (hlevT _)).trans
          ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) (hφp j))))
      have q₂ : (c.lev (bas'.symm (bas (Pi.single j 1))) ≫ χ.hom).left ≫ e.hom.left ≫ ν.φ ≫ φ₀.hom.left =
          f ≫ (t.pt j).left := by
        rw [hee, hχp]
        exact hψp j
      refine Eq.trans ?_ (q₂.trans q₁.symm)
      simp only [Over.comp_left, Category.assoc]
  refine ⟨c, (χ ≪≫ e).hom.left, (χ.hom ⊗ₘ χ.hom).left ≫ (e.hom ⊗ₘ e.hom).left, isGrpPullback_of_iso _, ⟨?_, ?_⟩,
    LBIso.trans c.isLB (pull_isLB (DVR.linComb_isLB _ t'.isLB _ _) _) (pull_isLB (DVR.linComb_isLB _ tT.PP.isLB _ _) _)
      hχL h₃, fun v => ?_, hu, hpbS⟩
  · rw [← Over.comp_left, ← Over.comp_left, ← Over.comp_left]
    simp
  · rw [← Over.comp_left, ← Over.comp_left, ← Over.comp_left]
    simp
  · rw [← key]
    simp
