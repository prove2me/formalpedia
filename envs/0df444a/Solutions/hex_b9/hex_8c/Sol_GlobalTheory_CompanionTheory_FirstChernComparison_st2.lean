-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FirstChernComparison.st2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:11.885247+00:00
-- url     : https://prove2.me/submissions/0df59f31-ed7e-45b3-976f-393331699cc9

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_23.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullTransport
import Theorems.hex_e7.hex_b3.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_isLog_dlog
import Theorems.hex_4f.hex_f8.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_lam_r
import Theorems.hex_d8.hex_69.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_sharp_r
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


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
universe w w' u₁ v₁ u₂ v₂ u₃ v₃
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* OC l}
  {C : Type 1} [Category.{0} C] {G : C ⥤ El (PX q κ)} {D : E.LineData X} (k : Bool) (n : ℕ)
namespace GlobalTheory.CompanionTheory.FirstChernComparison
theorem _root_.solution (Λ : E.Lift G D) (s : ComposableArrows C 2) (y : (G.obj (s.obj (Fin.last 2))).1.obj.Acr n)
    (hy : y = dlog (DD k (G.obj (s.obj (Fin.last 2))).1.obj n) (l * n) ((lam k n Λ).r s).val) :
    E.IsLog (G.obj (s.obj (Fin.last 2))).1.obj n (E.tei (G.obj (s.obj (Fin.last 2))).1.obj (Λ.r s)) y := by
  rw [hy]
  have h1 : (G.obj (s.obj (Fin.last 2))).1.obj.sharp (Λ.r s).val = 1 :=
    sharp_r Λ (s.map' 0 1) (s.map' 1 2) (s.map' 0 2) (by rw [← Functor.map_comp]; rfl)
  exact isLog_dlog k _ n _ h1 _ (lam_r k n Λ s)
end GlobalTheory.CompanionTheory.FirstChernComparison
