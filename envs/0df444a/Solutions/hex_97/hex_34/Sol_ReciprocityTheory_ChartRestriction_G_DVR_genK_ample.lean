-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.genK_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:24:18.106652+00:00
-- url     : https://prove2.me/submissions/33b1561d-820a-4896-9294-442ebd550621

import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_ac.hex_79.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenAmple
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_flatIso_isGen
import Theorems.hex_f6.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_nonzeroLocus_secOfIso
import Theorems.hex_82.hex_f9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_nonzeroLocus_pullSec
import Theorems.hex_d0.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_sec_pow
import Theorems.hex_98.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_nonzeroLocus_cast
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB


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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hLaws : Laws) {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
    {H : Geo.Tor.Host E} {t : Geo.Tor.SAB H (Spec (CommRingCat.of V))}
    (P : Geo.Tor.PELUnif (IsLocalRing.maximalIdeal V) t) {k : ℕ} (hk : 4 ≤ k) :
    ⨆ s : P.U.SecK k, nonzeroLocus s = ⊤ := by
  classical
  obtain ⟨hgen, -⟩ := hLaws.ample (Spec (CommRingCat.of (FractionRing V))) P.A k hk
  obtain ⟨M, s, hs⟩ := hgen ⊤ (isAffineOpen_top _)
  obtain ⟨w, hw⟩ := P.U.ext
  set ι := (P.A.A.hom ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of (FractionRing V))).Opens)).ι with hι
  have hrange : Set.range P.U.gen.hom.left.base ⊆ Set.range ι.base := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    trivial
  set ψ := IsOpenImmersion.lift ι P.U.gen.hom.left hrange with hψdef
  have hψ : ψ ≫ ι = P.U.gen.hom.left := IsOpenImmersion.lift_fac _ _ _
  rw [eq_top_iff]
  intro y _
  have hy : ψ y ∈ (⨆ i, nonzeroLocus (s i)) := by rw [hs]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  let t1 := pullSec P.A.L (fun _ : Fin k => ι) (fun _ => 1) (s i) ψ
  have h1 : y ∈ nonzeroLocus t1 := nonzeroLocus_pullSec P.A.L _ _ (s i) ψ hi
  let t1' : LB.Sec (LB.LinComb P.A.L (fun _ : Fin k => P.U.gen.hom.left) (fun _ => 1)) :=
    (funext fun _ => hψ : (fun _ : Fin k => ψ ≫ ι) = fun _ => P.U.gen.hom.left) ▸ t1
  have h1' : y ∈ nonzeroLocus t1' := by rw [nonzeroLocus_cast]; exact h1
  obtain ⟨t2, ht2⟩ := exists_sec_pow P.A.L P.A.isLB P.U.gen.hom.left k (by omega) t1'
  let t3 : P.U.SecK k := secOfIso (u := flatIso P.A.L P.U.LG.L P.U.gen.hom.left (Limits.pullback.fst t.G.hom (jK V)) w
      (fun _ : Fin 1 => (k : ℤ))) t2 (flatIso_isGen _ _ _ _ w hw _) (linComb_isLB _ P.U.LG.isLB _ _)
      (linComb_isLB _ P.A.isLB _ _)
  have h3 : y ∈ nonzeroLocus t3 := nonzeroLocus_secOfIso _ _ _ _ _ (ht2 h1')
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t3, h3⟩
end ReciprocityTheory.ChartRestriction.G.DVR
