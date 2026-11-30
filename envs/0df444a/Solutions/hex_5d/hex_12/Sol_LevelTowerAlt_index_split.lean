-- Prove2me | solution 1 for LevelTowerAlt.index_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:22:49.810628+00:00
-- url     : https://prove2.me/submissions/c1535e7b-d87c-432e-bd95-dd186029cf45

import Definitions.hex_d2.hex_c5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsSmulMemEig
import Definitions.hex_6c.hex_92.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogIndexOfOrthogonalFamily
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_d9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PLocalChange
import Definitions.hex_0c.hex_4e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LinearIndependentImg
import Theorems.hex_f0.hex_5d.Thm_LevelTowerAlt_mem_span_I
import Theorems.hex_05.hex_c1.Thm_LevelTowerAlt_tor_le_eig
import Theorems.hex_3e.hex_92.Thm_LevelTowerAlt_range_append
import Theorems.hex_5a.hex_31.Thm_LevelTowerAlt_coeff_eq_zero
import Theorems.hex_eb.hex_cc.Thm_LevelTowerAlt_index_abstract
import Theorems.hex_db.hex_61.Thm_LevelTowerAlt_index_quot
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_86.Thm_LevelTowerAlt_Sub_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open LevelTowerAlt
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights
variable {E L Ψ V : Type} [Field E] [NumberField E] [Field L] [NumberField L] [AddCommGroup V] [Module L V]
  [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V)
variable {s : Ψ ⊕ Ψ} {r k : ℕ} {w : Fin r → V} {q : Fin k → A.Λ}
namespace LevelTowerAlt
theorem _root_.solution (hb : LinearIndependent L (Fin.append w fun c => (q c : V)))
    (h3 : ∀ a, w a ∈ Submodule.span L (A.I : Set V))
    (h4 : ∀ x ∈ A.tor s, x ∈ Submodule.span L (Set.range w)) (hq : ∀ c, (q c : V) ∈ A.eig s) :
    (Submodule.span (𝓞 L) (Set.range (Fin.append w fun c => (q c : V)))).toAddSubgroup.relIndex
        (A.eig s).toAddSubgroup =
      (Submodule.span (𝓞 L) (Set.range w)).toAddSubgroup.relIndex (A.tor s).toAddSubgroup *
        (Submodule.span (𝓞 L) (Set.range fun c => A.f (q c))).toAddSubgroup.relIndex (A.img s).toAddSubgroup ∧
    (A.eig s).toAddSubgroup.relIndex
        (Submodule.span (𝓞 L) (Set.range (Fin.append w fun c => (q c : V)))).toAddSubgroup =
      (A.tor s).toAddSubgroup.relIndex (Submodule.span (𝓞 L) (Set.range w)).toAddSubgroup := by
  have hB₁L : ∀ x ∈ Submodule.span (𝓞 L) (Set.range w), x ∈ Submodule.span L (Set.range w) := fun x hx =>
    Submodule.span_le_restrictScalars (𝓞 L) L _ hx
  have hwI : Submodule.span L (Set.range w) ≤ Submodule.span L (A.I : Set V) :=
    Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact h3 a)
  have hB₂ : Submodule.span (𝓞 L) (Set.range fun c => (q c : V)) ≤ A.eig s :=
    Submodule.span_le.2 (by rintro _ ⟨c, rfl⟩; exact hq c)
  have k1 : (Submodule.span (𝓞 L) (Set.range w) ⊔ Submodule.span (𝓞 L) (Set.range fun c => (q c : V))) ⊓ A.tor s =
      Submodule.span (𝓞 L) (Set.range w) ⊓ A.tor s := by
    refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
    intro x hx'
    obtain ⟨hx, hxT⟩ := Submodule.mem_inf.1 hx'
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 L)).1 hz
    have h5 := Submodule.sub_mem _ (h4 _ hxT) (hB₁L y hy)
    rw [add_sub_cancel_left] at h5
    have h6 := coeff_eq_zero hb c h5
    refine Submodule.mem_inf.2 ⟨?_, hxT⟩
    rw [h6]
    simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using hy
  have h := index_abstract (tor_le_eig A s) hB₂ (fun x hx hxM => Submodule.mem_inf.2
    ⟨mem_span_I A (Submodule.mem_inf.1 hxM).1 (hwI (hB₁L x hx)), (Submodule.mem_inf.1 hxM).2⟩) k1
  have h' := index_quot (M := A.eig s) (T := A.tor s) A.f inf_le_left q hq fun x hx =>
    (A.ker x).trans ⟨fun h => Submodule.mem_inf.2 ⟨h, (Submodule.mem_inf.1 hx).2⟩, fun h => (Submodule.mem_inf.1 h).1⟩
  rw [h'] at h
  rw [range_append, Submodule.span_union]
  exact h
end LevelTowerAlt
