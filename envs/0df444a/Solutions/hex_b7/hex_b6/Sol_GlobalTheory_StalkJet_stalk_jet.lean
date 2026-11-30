-- Prove2me | solution 1 for GlobalTheory.StalkJet.stalk_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:55.00559+00:00
-- url     : https://prove2.me/submissions/b1d6b4ea-6d93-46a3-939d-056e2401ca74

import Mathlib
import Definitions.hex_8c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TopLeAlgOverHom
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Theorems.hex_44.hex_23.Thm_GlobalTheory_StalkJet_isLocalRing_of_aug
import Theorems.hex_62.hex_2c.Thm_GlobalTheory_StalkJet_exists_factor
import Theorems.hex_8e.hex_42.Thm_GlobalTheory_StalkJet_jet_of_mono
import Theorems.hex_8a.hex_0c.Thm_GlobalTheory_AddCurve_algOverHom_comp
import Theorems.hex_5e.hex_8b.Thm_GlobalTheory_ChartUniv_jetAug_eq
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF GlobalTheory.CubeFib
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AddCurve
open GlobalTheory GlobalTheory.StalkJet
variable {k : Type} [Field k]
namespace GlobalTheory.StalkJet
theorem _root_.solution : ∀ (k : Type) [Field k] (B : Over (Sp k)) [GrpObj B] [IsCommMonObj B], Smooth B.hom → ∀ (g : ℕ) (F : FGLaw k g) (x : ∀ m : ℕ, algOver k (JetR k (Fin 1 × Fin g) m) ⟶ B), IsChartJ B F x → ∀ (b : B.left), b = η[B].left (closedPoint k) → ∀ [Algebra k (B.left.presheaf.stalk b)], B.left.fromSpecStalk b ≫ B.hom = spMap (algebraMap k (B.left.presheaf.stalk b)) → ∀ m : ℕ, ∃ τ : B.left.presheaf.stalk b →ₐ[k] JetR k (Fin 1 × Fin g) m, spMap (τ : B.left.presheaf.stalk b →+* JetR k (Fin 1 × Fin g) m) ≫ B.left.fromSpecStalk b = (x m).left ∧ Function.Surjective τ ∧ ∀ a, τ a = 0 ↔ a ∈ maximalIdeal (B.left.presheaf.stalk b) ^ (m + 1) := by
  intro k _ B _ _ hB g F x hx b hb _ hs m
  haveI := hB
  let aJ : JetR k (Fin 1 × Fin g) m →ₐ[k] k := Chart.jetAug k _ m
  have hJ : RingHom.ker aJ ^ (m + 1) = ⊥ := Chart.ker_jetAug_pow _ m
  haveI := isLocalRing_of_aug aJ hJ
  have h0 : algOverHom (jetZeroR k _ m) ≫ x m = 1 := hx.zero m
  have hxa : algOverHom aJ ≫ x m = 1 := by
    have : aJ = (Chart.jetAug k _ 0).comp (jetZeroR k _ m) := GlobalTheory.ChartUniv.jetAug_eq _ m
    rw [this, ← algOverHom_comp, Category.assoc, h0, MonObj.comp_one]
  have he : (1 : algOver k k ⟶ B).left (closedPoint k) = b := by
    rw [hb]
    show η[B].left ((toUnit (algOver k k)).left (closedPoint k)) = _
    exact congrArg η[B].left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have hxb : (x m).left (closedPoint _) = b := by
    haveI : IsLocalHom (aJ : JetR k (Fin 1 × Fin g) m →+* k) :=
      IsLocalHom.of_surjective _ (fun c => ⟨algebraMap _ _ c, aJ.commutes c⟩)
    rw [← he, ← hxa, ← IsLocalRing.comap_closedPoint (aJ : JetR k (Fin 1 × Fin g) m →+* k)]
    rfl
  obtain ⟨ε, hεl, hε⟩ := exists_factor b hs (1 : algOver k k ⟶ B) he
  obtain ⟨τ, -, hτ⟩ := exists_factor b hs (x m) hxb
  let s : algOver k (B.left.presheaf.stalk b) ⟶ B := Over.homMk (B.left.fromSpecStalk b) hs
  haveI : Mono s.left := inferInstanceAs (Mono (B.left.fromSpecStalk b))
  have hker : RingHom.ker ε = maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε (fun c => ⟨algebraMap _ _ c, ε.commutes c⟩))
  have := jet_of_mono (x m) h0 (fun κ' => hx.univ κ' m) s ε (Over.OverMorphism.ext hε) τ (Over.OverMorphism.ext hτ)
  rw [hker] at this
  exact ⟨τ, hτ, this⟩
end GlobalTheory.StalkJet
