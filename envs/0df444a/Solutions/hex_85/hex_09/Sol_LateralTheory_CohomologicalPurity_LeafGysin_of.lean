-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafGysin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:18.607453+00:00
-- url     : https://prove2.me/submissions/b2ba82a0-84df-49ea-8aa6-1e122106f1e0

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
import Theorems.hex_24.hex_d3.Thm_LateralTheory_CohomologicalPurity_GysinPf_mono_opn
import Theorems.hex_81.hex_bf.Thm_LateralTheory_CohomologicalPurity_GysinPf_castHs_bij
import Theorems.hex_80.hex_70.Thm_LateralTheory_CohomologicalPurity_GysinPf_castHs_pull
import Theorems.hex_c3.hex_7a.Thm_LateralTheory_CohomologicalPurity_GysinPf_castHs_val
import Theorems.hex_34.hex_98.Thm_LateralTheory_CohomologicalPurity_GysinPf_fgt_pull
import Theorems.hex_5e.hex_af.Thm_LateralTheory_CohomologicalPurity_GysinPf_fgt_red
import Theorems.hex_c0.hex_37.Thm_LateralTheory_CohomologicalPurity_GysinPf_exact_cast
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open GysinPf
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (hBd : LeafBd) (hPur : LeafPur) : LeafGysin := by
  intro hH d
  obtain ⟨δ, hex, hnatδ, hredδ⟩ := hBd
  obtain ⟨pur, hp⟩ := hPur hH d
  classical
  let gys : ∀ (q : ℕ) (P : SP d) (n i : ℤ), Ht q (sch.obj P.Z) n i →+ Ht q (sch.obj P.X) (n + 2 * d) (i + d) :=
    fun q P n i => (Hs.fgt q (opn P.U) (n + 2 * d) (i + d)).comp (pur q P n i)
  let rs : ∀ (q : ℕ) (P : SP d) (n i : ℤ), Ht q (sch.obj P.U) (n + 2 * d - 1) (i + d) →+ Ht q (sch.obj P.Z) n i :=
    fun q P n i => if h : q ≠ 0 ∧ IsUnit (q : Γ(P.X, ⊤)) then
      (AddEquiv.ofBijective _ ((@hp q ⟨h.1⟩ P h.2).1 n i)).symm.toAddMonoidHom.comp
        ((castHs (i + d) (show n + 2 * d - 1 + 1 = n + 2 * d by ring)).comp (δ q (opn P.U) (n + 2 * d - 1) (i + d)))
      else 0
  have hrs : ∀ (q : ℕ) [NeZero q] (P : SP d) (_ : IsUnit (q : Γ(P.X, ⊤))) (n i : ℤ) u,
      pur q P n i (rs q P n i u) =
        castHs (i + d) (show n + 2 * d - 1 + 1 = n + 2 * d by ring) (δ q (opn P.U) (n + 2 * d - 1) (i + d) u) := by
    intro q _ P hq n i u
    simp only [rs, dif_pos (⟨NeZero.ne q, hq⟩ : q ≠ 0 ∧ IsUnit (q : Γ(P.X, ⊤)))]
    exact AddEquiv.ofBijective_apply_symm_apply (pur q P n i) ((hp q P hq).1 n i)
  refine ⟨gys, rs, ?_⟩
  intro q _ P hq
  obtain ⟨hbij, hnat, hproj, hred⟩ := hp q P hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n i
    have ex := hex q (opn P.U) (mono_opn _) (n + 2 * d - 1) (i + d)
    have ex' := hex q (opn P.U) (mono_opn _) (n + 2 * d) (i + d)
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine Iff.trans ?_ (ex.2.1 x)
      constructor
      · intro h
        have h2 := congrArg (pur q P n i) h
        rw [hrs q P hq, map_zero] at h2
        exact (castHs_bij _ _).1 (by rw [h2, map_zero])
      · intro h
        apply (hbij n i).1
        rw [hrs q P hq, h, map_zero, map_zero]
    · intro y
      refine (exact_cast (i + d) (show n + 2 * d - 1 + 1 = n + 2 * d by ring) _ ex.2.2 (pur q P n i y)).trans ?_
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, (hbij n i).1 ((hrs q P hq n i x).trans hx)⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, (hrs q P hq n i x).symm⟩
    · intro z
      refine (ex'.1 z).trans ?_
      constructor
      · rintro ⟨s, rfl⟩
        obtain ⟨y, rfl⟩ := (hbij n i).2 s
        exact ⟨y, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨_, rfl⟩
  · intro P' φ n i
    have hq' : IsUnit (q : Γ(P'.X, ⊤)) := by
      have := hq.map (φ.f.appTop).hom
      rwa [map_natCast] at this
    refine ⟨?_, ?_⟩
    · intro a
      change _ = Hs.fgt q (opn P'.U) _ _ (pur q P' n i _)
      rw [← hnat, fgt_pull]
      rfl
    · intro u
      apply ((hp q P' hq').1 n i).1
      rw [← hnat, hrs q P hq, hrs q P' hq', castHs_pull]
      exact congrArg _ (hnatδ q _ _ (opnMap φ.f _ _ φ.le) (mono_opn _) (mono_opn _) _ _ u)
  · exact hproj
  · intro r hr n i
    have : NeZero r := ⟨fun h => by subst h; exact NeZero.ne q (Nat.eq_zero_of_zero_dvd hr)⟩
    have hr' : IsUnit (r : Γ(P.X, ⊤)) := by
      obtain ⟨k, hk⟩ := hr
      rw [hk, Nat.cast_mul] at hq
      exact isUnit_of_mul_isUnit_left hq
    refine ⟨?_, ?_⟩
    · intro a
      exact fgt_red _ _ _ _ (hred r hr n i a)
    · intro u
      apply ((hp r P hr').1 n i).1
      apply Subtype.ext
      rw [hrs r P hr', hred r hr, hrs q P hq]
      exact castHs_val _ _ _ _ (hredδ q r hr _ (mono_opn _) _ _ u)
end LateralTheory.CohomologicalPurity
