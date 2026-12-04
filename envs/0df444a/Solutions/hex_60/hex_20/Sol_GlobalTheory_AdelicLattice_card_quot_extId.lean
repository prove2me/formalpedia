-- Prove2me | solution 1 for GlobalTheory.AdelicLattice.card_quot_extId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:44:10.327831+00:00
-- url     : https://prove2.me/submissions/f0e6ba29-560a-46d6-9da5-c2cc77d1045b

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Theorems.hex_1e.hex_e2.Thm_GlobalTheory_AdelicLattice_card_quot_smul_top_of_flat
import Theorems.hex_fc.hex_41.Thm_GlobalTheory_AdelicLattice_inclLat_smul
import Theorems.hex_d0.hex_7e.Thm_GlobalTheory_AdelicLattice_exists_inclLat_add
import Theorems.hex_c7.hex_e3.Thm_GlobalTheory_AdelicLattice_exists_eq_smul_of_inclLat
import Theorems.hex_6e.hex_20.Thm_GlobalTheory_AdelicLattice_card_quot_eq_of_dense
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_AdelicLattice_finrank_lattice
import Theorems.hex_bc.hex_a1.Thm_GlobalTheory_AdelicLattice_exists_approx
import Theorems.hex_fc.hex_10.Thm_GlobalTheory_RowLev_Inhab_exists_approx
import Theorems.hex_31.hex_ea.Thm_GlobalTheory_RowLev_Inhab_exists_reduction
import Theorems.hex_a2.hex_50.Thm_GlobalTheory_RowLev_Inhab_ker_eq_extId


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice
namespace GlobalTheory.AdelicLattice
theorem _root_.solution : ∀ (I : AutInst) (p : ℕ) (w : HeightOneSpectrum (𝓞 I.E)), p.Prime → Ideal.absNorm w.asIdeal = p → Nat.card (I.Lf ⧸ (extId I w.asIdeal • (⊤ : Submodule (IntAf I.F I.E) I.Lf))) = p ^ I.n := by
  intro I p w hp hw
  obtain ⟨r, hr⟩ := Inhab.exists_reduction (F := I.F) p hp w hw
  have hk := Inhab.ker_eq_extId hp.ne_zero r hr
  have hpw : (p : 𝓞 I.E) ∈ w.asIdeal := (hr _).1 (by rw [map_natCast, map_natCast, ZMod.natCast_self])
  have hab : ∀ a ∈ w.asIdeal, Inhab.psi I.F I.E a ∈ extId I w.asIdeal :=
    fun a ha => Ideal.subset_span ⟨a, ha, rfl⟩
  have hba : ∀ s ∈ extId I w.asIdeal, ∃ a ∈ w.asIdeal, ∃ t : IntAf I.F I.E,
      s = Inhab.psi I.F I.E a + (p : IntAf I.F I.E) * t := by
    intro s hs
    obtain ⟨b, t, e⟩ := Inhab.exists_approx hp.ne_zero s
    refine ⟨b, (hr b).1 ?_, t, e⟩
    have h0 : r s = 0 := (RingHom.mem_ker).1 (hk.ge hs)
    rw [e, r.map_add, r.map_mul, map_natCast r p, ZMod.natCast_self, zero_mul, add_zero] at h0
    exact h0
  refine (card_quot_eq_of_dense (Inhab.psi I.F I.E) (inclLat I) (inclLat_smul I) p w.asIdeal
    (extId I w.asIdeal) hpw hab hba (exists_inclLat_add I hp.ne_zero)
    (exists_eq_smul_of_inclLat I hp.ne_zero)).trans ?_
  have hfin : Finite (𝓞 I.E ⧸ w.asIdeal) := (Ideal.absNorm_ne_zero_iff _).1 (by rw [hw]; exact hp.ne_zero)
  have : Module.Finite (𝓞 I.E) I.L := Module.Finite.iff_fg.2 I.L_fg
  have h := card_quot_smul_top_of_flat (N := I.L) w.asIdeal
  rw [finrank_lattice, ← Submodule.cardQuot_apply w.asIdeal, ← Ideal.absNorm_apply, hw] at h
  exact h
end GlobalTheory.AdelicLattice
