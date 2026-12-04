-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstChernComparison.pull_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:18:30.232069+00:00
-- url     : https://prove2.me/submissions/7e6f4b91-d3d3-40e5-a4ff-679e51020358

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {R : Type} [CommRing R] {Th : Type u} [Category.{v} Th] {Ec : Type u'} [Category.{v'} Ec]
  {C : Type u''} [Category.{v''} C]
namespace GlobalTheory.CompanionTheory.FirstChernComparison
theorem _root_.solution (F : Th ⥤ ModuleCat.{w} R) (F' : Ec ⥤ ModuleCat.{w'} R) (m : Mor F F' (RingHom.id R)) (G : C ⥤ Ec)
    (x : H F 2) (c : Cn ((G ⋙ m.G) ⋙ F) 2) (hc : d _ 2 c = 0)
    (h : (cx _).cls c hc = (Mor.restrict F (G ⋙ m.G)).pull 2 x) :
    ∃ hz : d (G ⋙ F') 2 (fun s => m.τ _ (c s)) = 0,
      (cx _).cls _ hz = (Mor.restrict F' G).pull 2 (m.pull 2 x) := by
  let m' : Mor ((G ⋙ m.G) ⋙ F) (G ⋙ F') (RingHom.id R) :=
    ⟨𝟭 _, fun T => m.τ (G.obj T), fun φ x => m.nat (G.map φ) x⟩
  have hz : d (G ⋙ F') 2 (fun s => m.τ _ (c s)) = 0 := by
    have := m'.d_pullC 2 c
    rw [hc, map_zero] at this
    exact this
  refine ⟨hz, ?_⟩
  have e1 := CrystallineSemistableComparison.P.mapH_cls m'.hom 2 c hc hz
  have e2 : (Mor.restrict F' G).pull 2 (m.pull 2 x) = m'.pull 2 ((Mor.restrict F (G ⋙ m.G)).pull 2 x) := by
    have a := (CrystallineSemistableComparison.P.pull_comp m (Mor.restrict F' G) 2 x).1
    have b := (CrystallineSemistableComparison.P.pull_comp (Mor.restrict F (G ⋙ m.G)) m' 2 x).1
    exact a.symm.trans b
  rw [e2, ← h]
  exact e1.symm
end GlobalTheory.CompanionTheory.FirstChernComparison
