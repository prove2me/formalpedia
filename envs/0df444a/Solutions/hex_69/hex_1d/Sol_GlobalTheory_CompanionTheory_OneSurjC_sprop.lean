-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.sprop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:08.94008+00:00
-- url     : https://prove2.me/submissions/89051c2d-c56c-4402-8e03-645045eb2709

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_9a.hex_cc.Thm_GlobalTheory_CompanionTheory_OneSurjC_piB
import Theorems.hex_41.hex_65.Thm_GlobalTheory_CompanionTheory_OneSurjC_cl_dh
import Theorems.hex_de.hex_ce.Thm_GlobalTheory_CompanionTheory_OneSurjC_sc_d
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {A : Sy.{w} R ι} {B : Sy.{w'} R ι} (m : A.Hom B) (a : ℕ)
    (σ : ∀ S : Finset ι, S.Nonempty → ((B.K S).H a →ₗ[R] (A.K S).H a))
    (h1 : ∀ S hS x, (m.φ S).mapH a (σ S hS x) = x)
    (h2 : ∀ {S T : Finset ι} (h : S ⊆ T) hS hT x, σ T hT ((B.res h).mapH a x) = (A.res h).mapH a (σ S hS x))
    (p : ℕ) (y : (cc B).dcx.X p a) (hy : (cc B).dcx.dv p a y = 0)
    (hb : (cc B).dcx.dh p a y ∈ ((cc B).dcx.col (p + 1)).B a) :
    ∃ x : (cc A).dcx.X p a, (cc A).dcx.dv p a x = 0 ∧ (cc A).dcx.dh p a x ∈ ((cc A).dcx.col (p + 1)).B a ∧
      (hm m).f p a x - y ∈ ((cc B).dcx.col p).B a := by
  have hyi : ∀ i, (B.K (ent i)).d a (y i) = 0 := fun i => congrFun hy i
  choose x hx hxe using fun i : Fin (p + 1) → ι =>
    (P.cls_surj (A.K (ent i)) a).1 (σ _ (ent_ne i) ((B.K _).cls (y i) (hyi i)))
  have hvx : (cc A).dcx.dv p a x = 0 := funext hx
  have hdx : (cc A).dcx.dv (p + 1) a ((cc A).dcx.dh p a x) = 0 := by
    rw [← (cc A).dcx.hv, hvx, map_zero]
  have hdy : (cc B).dcx.dv (p + 1) a ((cc B).dcx.dh p a y) = 0 := by
    rw [← (cc B).dcx.hv, hy, map_zero]
  refine ⟨x, hvx, ?_, ?_⟩
  · refine (piB A (p + 1) a _).2 fun t => ?_
    have c1 := cl_dh A a p x hx (fun t => congrFun hdx t)
    have c2 := cl_dh B a p y hyi (fun t => congrFun hdy t)
    have cx : cl A a p x hx = sc σ p (cl B a p y hyi) := funext fun i => (hxe i).symm
    have z0 : cl B a (p + 1) ((B.term a).cech.d p y) (fun t => congrFun hdy t) = 0 :=
      funext fun t => ((P.cls_surj _ a).2.1 _ _).2 ((piB B (p + 1) a _).1 hb t)
    have z1 : sc σ (p + 1) (0 : (B.coh a).cech.X (p + 1)) = 0 := funext fun t => map_zero _
    have z2 : cl A a (p + 1) ((A.term a).cech.d p x) (fun t => congrFun hdx t) = 0 := by
      rw [c1, cx, ← sc_d σ h2, ← c2, z0, z1]
    exact ((P.cls_surj _ a).2.1 _ _).1 (congrFun z2 t)
  · refine (piB B p a _).2 fun i => ?_
    have h := h1 (ent i) (ent_ne i) ((B.K _).cls (y i) (hyi i))
    rw [hxe i, P.mapH_cls (m.φ (ent i)) a (x i) (hx i) (by rw [(m.φ _).comm, hx, map_zero])] at h
    exact ((P.cls_surj _ a).2.2.1 _ _ _ _).1 h
end GlobalTheory.CompanionTheory.OneSurjC
