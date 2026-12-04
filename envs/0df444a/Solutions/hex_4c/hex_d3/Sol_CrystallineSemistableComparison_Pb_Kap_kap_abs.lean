-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.kap_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:00:24.997233+00:00
-- url     : https://prove2.me/submissions/5bf5bfca-4385-4aff-bbe8-b368d6b346e4

import Mathlib
import Definitions.hex_9e.hex_1d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_FinDefs
import Definitions.hex_cd.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ExistsLim
import Theorems.hex_72.hex_80.Thm_CrystallineSemistableComparison_Pb_Kap_ext_P
import Theorems.hex_bb.hex_6e.Thm_CrystallineSemistableComparison_Pb_Kap_exists_lim
import Theorems.hex_38.hex_9e.Thm_GlobalTheory_CompanionTheory_UntiltRegular_key
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {S : LevSys R} {G : Model l K → Prop}
  {D : Dat R} {c1K : ∀ {M : Model l K}, D.Ch M → HdR M.q 2 → Prop}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (hR : R.Facts) (hi : ∀ c, R.i c ∈ R.P) (hS : S.Good) (P : RhoSys S G D c1K) : Nonempty (KapA G D c1K) := by
  classical
  obtain ⟨kP, hkP⟩ : ∃ kP : ∀ {M : Model l K} (a : D.Ch M), G M → ∀ j : ℕ,
      (D.H a).N j →+ (Module.Dual K (HdR M.q j) →+ R.P),
      ∀ {M : Model l K} (a : D.Ch M) (hM : G M) (j m : ℕ) x f, P.ρ a j m x f →
        ∀ φ, (S.L m).toB (kP a hM j x φ) = f φ :=
    ⟨fun a hM j => (exists_lim hS P a hM j).choose,
      fun a hM j m x f hf φ => (exists_lim hS P a hM j).choose_spec m x f hf φ⟩
  let κ : ∀ {M : Model l K} (a : D.Ch M) (j : ℕ), (D.H a).N j →+ (Module.Dual K (HdR M.q j) →+ R.B) :=
    fun {M} a j => if hM : G M then (AddMonoidHom.compHom R.P.subtype.toAddMonoidHom).comp (kP a hM j) else 0
  have hκ : ∀ {M : Model l K} (a : D.Ch M) (hM : G M) (j : ℕ) x φ,
      κ a j x φ = ((kP a hM j x φ : R.P) : R.B) := by
    intro M a hM j x φ
    rw [show κ a j = (AddMonoidHom.compHom R.P.subtype.toAddMonoidHom).comp (kP a hM j) from dif_pos hM]
    rfl
  have hB : ∀ u v : R.P, (∀ m, (S.L m).toB u = (S.L m).toB v) → (u : R.B) = v :=
    fun u v h => congrArg Subtype.val (ext_P hS h)
  refine ⟨{ κ := κ, lin := ?_, lin' := ?_, act := ?_, nat := ?_, fil := ?_, cup := ?_, one := ?_, c1 := ?_ }⟩
  · intro M a hM j c x φ
    rw [hκ a hM, hκ a hM]
    refine hB (kP a hM j (c • x) φ) (⟨R.i c, hi c⟩ * kP a hM j x φ) fun m => ?_
    obtain ⟨f, hf⟩ := P.ex a hM j m x
    rw [hkP a hM j m _ _ (P.smul a hM j m c x f hf), map_mul, hkP a hM j m x f hf,
      (hS.lev m).ι_lam c ⟨R.i c, hi c⟩ rfl] <;> rfl
  · intro M a hM j kk x φ
    rw [hκ a hM, hκ a hM]
    refine hB (kP a hM j x (kk • φ)) (⟨R.o kk, hR.o_mem kk⟩ * kP a hM j x φ) fun m => ?_
    obtain ⟨f, hf⟩ := P.ex a hM j m x
    rw [hkP a hM j m x f hf, map_mul, hkP a hM j m x f hf, P.lin' a hM j m x f hf kk φ,
      (hS.lev m).toB_K kk ⟨R.o kk, hR.o_mem kk⟩ rfl]
  · intro M a hM j σ x φ
    rw [hκ a hM, hκ a hM]
    refine hB (kP a hM j ((D.H a).act j σ x) φ)
      ⟨R.σ σ (kP a hM j x φ), hR.σ_mem σ _ (kP a hM j x φ).2⟩ fun m => ?_
    obtain ⟨f, hf⟩ := P.ex a hM j m x
    rw [hkP a hM j m _ _ (P.act a hM j m σ x f hf),
      ← (hS.lev m).σB_toB σ (kP a hM j x φ) ⟨R.σ σ (kP a hM j x φ), hR.σ_mem σ _ (kP a hM j x φ).2⟩ rfl,
      hkP a hM j m x f hf] <;> rfl
  · intro M N u hu a b μ hM hN j x φ
    rw [hκ a hM, hκ b hN]
    refine hB _ _ fun m => ?_
    obtain ⟨f, hf⟩ := P.ex b hN j m x
    obtain ⟨f', hf'⟩ := P.ex a hM j m (D.pullH μ j x)
    rw [hkP a hM j m _ f' hf', hkP b hN j m x f hf]
    exact P.nat μ hM hN j m x f f' hf hf' φ
  · intro M a hM j n r x φ hfil hφ
    rw [hκ a hM]
    rcases lt_or_ge n r with hnr | hrn
    · refine ⟨R.tB ^ (r - n) * (kP a hM j x φ : R.B),
        R.P.mul_mem (R.P.pow_mem hR.t_mem _) (kP a hM j x φ).2, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnr.le]
    · obtain ⟨f, hf⟩ := P.ex a hM j n x
      have hmem := P.fil a hM j n x f hf n r le_rfl hfil φ hφ
      rw [(hS.lev n).pdP_B (n - r) ⟨R.tB, hR.t_mem⟩ rfl, Ideal.mem_span_singleton'] at hmem
      obtain ⟨b0, hb0⟩ := hmem
      obtain ⟨y0, rfl⟩ := (hS.lev n).toB_surj b0
      have hz : (S.L n).toB (kP a hM j x φ - y0 * ⟨R.tB, hR.t_mem⟩ ^ (n - r)) = 0 := by
        rw [map_sub, map_mul, map_pow, hb0, hkP a hM j n x f hf, sub_self]
      obtain ⟨z, hz'⟩ := ((hS.lev n).toB_ker _).mp hz
      have hk : ((kP a hM j x φ : R.P) : R.B) - (y0 : R.B) * R.tB ^ (n - r) = R.tB ^ (n + 1) * z := hz'
      refine ⟨(y0 : R.B) + R.tB ^ (r + 1) * z,
        R.P.add_mem y0.2 (R.P.mul_mem (R.P.pow_mem hR.t_mem _) z.2), ?_⟩
      have e1 : R.tB ^ r * R.tB ^ (n - r) = R.tB ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hrn]
      have e2 : R.tB ^ r * R.tB ^ (n + 1) = R.tB ^ n * R.tB ^ (r + 1) := by
        rw [← pow_add, ← pow_add, show r + (n + 1) = n + (r + 1) by omega]
      linear_combination R.tB ^ r * hk + (y0 : R.B) * e1 + (z : R.B) * e2
  · intro M a hM i j x y z hc e e' b b' φ
    simp only [hκ a hM]
    have key := hB (kP a hM (i + j) z φ)
      (∑ s, ∑ s', kP a hM i x (b.coord s) * kP a hM j y (b'.coord s') *
        ⟨R.o (φ (cupK M.q rfl (b s) (b' s'))), hR.o_mem _⟩) ?_
    · rw [key]
      push_cast
      rfl
    intro m
    obtain ⟨f, hf⟩ := P.ex a hM i m x
    obtain ⟨g, hg⟩ := P.ex a hM j m y
    obtain ⟨hh, hhh⟩ := P.ex a hM (i + j) m z
    rw [hkP a hM (i + j) m z hh hhh, P.cup a hM m x y z f g hh hf hg hhh hc b b' φ, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [map_mul, map_mul, hkP a hM i m x f hf, hkP a hM j m y g hg,
      (hS.lev m).toB_K (φ (cupK M.q rfl (b s) (b' s'))) ⟨_, hR.o_mem _⟩ rfl]
  · intro M a hM x hx φ
    rw [hκ a hM]
    refine hB (kP a hM 0 x φ) ⟨R.o (φ (oneK M.q)), hR.o_mem _⟩ fun m => ?_
    obtain ⟨f, hf⟩ := P.ex a hM 0 m x
    rw [hkP a hM 0 m x f hf, P.one a hM m x f hf hx φ, (hS.lev m).toB_K (φ (oneK M.q)) ⟨_, hR.o_mem _⟩ rfl]
  · intro M a hM x c hx hc φ
    rw [hκ a hM]
    refine hB (kP a hM 2 x φ) ⟨R.o (φ c), hR.o_mem _⟩ fun m => ?_
    obtain ⟨f, hf⟩ := P.ex a hM 2 m x
    rw [hkP a hM 2 m x f hf, P.c1 a hM m x f c hf hx hc φ, (hS.lev m).toB_K (φ c) ⟨_, hR.o_mem _⟩ rfl]
end CrystallineSemistableComparison.Pb.Kap
