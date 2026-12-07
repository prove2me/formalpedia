-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CocCls.closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:30:26.633056+00:00
-- url     : https://prove2.me/submissions/4cce511b-51df-41fd-8f4f-16b37d23242b

import Mathlib
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_36.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerLogMultiplicativeStatement
import Definitions.hex_8a.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineCocycleClosed
import Theorems.hex_54.hex_5d.Thm_GlobalTheory_CompanionTheory_CocCls_dlog_rel
import Theorems.hex_0f.hex_56.Thm_GlobalTheory_CompanionTheory_CocCls_sub_one_mem
import Theorems.hex_0c.hex_c7.Thm_GlobalTheory_CompanionTheory_CocCls_red_um
import Theorems.hex_50.hex_f2.Thm_GlobalTheory_CompanionTheory_CocCls_red_Rf
import Theorems.hex_e1.hex_3a.Thm_GlobalTheory_CompanionTheory_CocCls_rel_closed
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_CompanionTheory_CocCls_map_id_of
import Theorems.hex_de.hex_f5.Thm_GlobalTheory_CompanionTheory_CocCls_dlog_arrow
import Theorems.hex_89.hex_11.Thm_GlobalTheory_CompanionTheory_CocCls_alt4
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GroundTheory.PAdicHodge
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CocCls
open CrystallineSemistableComparison.B
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {b : Base} {ht : b.t = 1}
  {κ : O →+* b.R ⧸ b.I} {C : Type 1} [Category.{0} C] {G : C ⥤ Thick ((schFn q).cr b ht κ)} {D : E.LineData X}
namespace GlobalTheory.CompanionTheory.CocCls
theorem _root_.solution (Λ : CLift G D) {R : Type} [CommRing R] (c : R →+* b.R) (N : ℕ)
    (hN : ∀ T k, N ≤ k → ∀ x ∈ (G.obj T).J, (k.factorial : (G.obj T).B) * (G.obj T).δ.dpow (k + 1) x = 0) :
    CH.d _ 2 (Λ.coc c N) = 0 := by
  funext s
  change ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast i s)).hom (Λ.coc c N (GlobalTheory.CatH.face i s)) = 0
  rw [Fin.sum_univ_four]
  have h0 : GlobalTheory.CatH.toLast (0 : Fin 4) s = 𝟙 _ := s.map_id _
  have h1 : GlobalTheory.CatH.toLast (1 : Fin 4) s = 𝟙 _ := s.map_id _
  have h2 : GlobalTheory.CatH.toLast (2 : Fin 4) s = 𝟙 _ := s.map_id _
  let f := s.map' 0 1
  let g := s.map' 1 2
  let h := s.map' 2 3
  have hgh : s.map' 1 3 = g ≫ h := s.map'_comp 1 2 3
  have hfg : s.map' 0 2 = f ≫ g := s.map'_comp 0 1 2
  have hfgh : s.map' 0 3 = f ≫ g ≫ h := (s.map'_comp 0 1 3).trans (congrArg _ hgh)
  have r0 : Λ.r (GlobalTheory.CatH.face 0 s) = Rf Λ g h (g ≫ h) := by rw [← hgh]; rfl
  have r1 : Λ.r (GlobalTheory.CatH.face 1 s) = Rf Λ (f ≫ g) h (f ≫ g ≫ h) := by rw [← hfgh, ← hfg]; rfl
  have r2 : Λ.r (GlobalTheory.CatH.face 2 s) = Rf Λ f (g ≫ h) (f ≫ g ≫ h) := by rw [← hfgh, ← hgh]; rfl
  have r3 : Λ.r (GlobalTheory.CatH.face 3 s) = Rf Λ f g (f ≫ g) := by rw [← hfg]; rfl
  have m0 := red_Rf Λ g h
  have m1 : red _ G (Rf Λ (f ≫ g) h (f ≫ g ≫ h)) = 1 := by
    have := red_Rf Λ (f ≫ g) h
    rwa [Category.assoc] at this
  have m2 := red_Rf Λ f (g ≫ h)
  have m3 : red _ G (um h G (Rf Λ f g (f ≫ g))) = 1 := by rw [red_um, red_Rf, map_one]
  have key := dlog_rel (G.obj (s.obj (Fin.last 3))).δ N (hN _) (sub_one_mem m0) (sub_one_mem m2) (sub_one_mem m1)
    (sub_one_mem m3) (congrArg Units.val (rel_closed Λ f g h))
  have v0 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 0 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 0 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (Rf Λ g h (g ≫ h)).val :=
    (map_id_of _ _ h0 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 3))).B)ˣ => dlog (G.obj (s.obj (Fin.last 3))).δ N u.val) r0)
  have v1 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 1 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 1 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (Rf Λ (f ≫ g) h (f ≫ g ≫ h)).val :=
    (map_id_of _ _ h1 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 3))).B)ˣ => dlog (G.obj (s.obj (Fin.last 3))).δ N u.val) r1)
  have v2 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 2 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 2 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (Rf Λ f (g ≫ h) (f ≫ g ≫ h)).val :=
    (map_id_of _ _ h2 _).trans (congrArg (fun u : ((G.obj (s.obj (Fin.last 3))).B)ˣ => dlog (G.obj (s.obj (Fin.last 3))).δ N u.val) r2)
  have v3 : ((G ⋙ B.OM _ c).map (GlobalTheory.CatH.toLast 3 s)).hom (Λ.coc c N (GlobalTheory.CatH.face 3 s)) =
      dlog (G.obj (s.obj (Fin.last 3))).δ N (um h G (Rf Λ f g (f ≫ g))).val :=
    Eq.trans (congrArg (fun u : ((G.obj (s.obj ⟨2, by omega⟩)).B)ˣ => (G.map h).φ (dlog (G.obj (s.obj ⟨2, by omega⟩)).δ N u.val)) r3)
      (dlog_arrow h N (red_Rf Λ f g))
  refine alt4 ?_
  exact (congrArg₂ (· + ·) v0 v2).trans (key.trans (congrArg₂ (· + ·) v1 v3).symm)
end GlobalTheory.CompanionTheory.CocCls
