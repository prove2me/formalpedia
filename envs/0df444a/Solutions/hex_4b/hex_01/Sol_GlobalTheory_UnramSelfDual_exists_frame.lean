-- Prove2me | solution 1 for GlobalTheory.UnramSelfDual.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T03:58:30.391238+00:00
-- url     : https://prove2.me/submissions/ed88ab1f-c814-4e2a-819f-57490e7925f1

import Mathlib
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsReflection
import Definitions.hex_5b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeProjectionMemOfUnitLength
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabLatInfStabVec
import Definitions.hex_23.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RestrHomSurjective
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsOfFixedInt
import Theorems.hex_7c.hex_8e.Thm_GlobalTheory_UnramSelfDual_exists_next
import Theorems.hex_97.hex_0b.Thm_GlobalTheory_UnramSelfDual_exists_family
import Theorems.hex_ce.hex_47.Thm_GlobalTheory_UnramSelfDual_exists_uniformiser
import Theorems.hex_1d.hex_51.Thm_GlobalTheory_UnramSelfDual_exists_norm
import Theorems.hex_56.hex_0a.Thm_GlobalTheory_UnramSelfDual_JR_herm
import Theorems.hex_e4.hex_e5.Thm_GlobalTheory_UnramSelfDual_sd_iff
import Theorems.hex_c7.hex_1e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeActions_sigR_mem
import Theorems.hex_2b.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryLatticeOrthogonal_sigR_mem
import Theorems.hex_41.hex_aa.Thm_GlobalTheory_SelfDualLatticeCompare_sigR_sigR
import Theorems.hex_e1.hex_1a.Thm_GlobalTheory_UnramConjUnit_exists_sub_conj_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.UnitaryLatticeOrthogonal Formalism.UG
open GlobalTheory GlobalTheory.UnramSelfDual
open GlobalTheory.SelfDualLatticeCompare IsLocalRing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F))
variable {M : ℕ} {J : Matrix (Fin M) (Fin M) E}
namespace GlobalTheory.UnramSelfDual
theorem _root_.solution (h : IsCMExt F E σ) (hv : UnramAt F E v) {m : ℕ}
    {J : Matrix (Fin (m + 1)) (Fin (m + 1)) E} (hJ : IsHermND σ J)
    {L : Submodule (OEv F E v) (Fin (m + 1) → Ev F E v)} (hL : IsSDLat σ J v L) :
    (∃ x ∈ L, hR (Fv F v) σ J x x = 1) ∧ ∀ x ∈ L, hR (Fv F v) σ J x x = 1 →
      ∃ e : Fin (m + 1) → Fin (m + 1) → Ev F E v, (∀ i, e i ∈ L) ∧
        (∀ i j, hform (sigR (Fv F v) σ) (JR (Fv F v) J) (e i) (e j) = if i = j then 1 else 0) ∧
        e 0 = x := by
  obtain ⟨p, q, hp, hpc, hpq, hq, hloc⟩ := exists_uniformiser v h
  have hθ := GlobalTheory.UnramConjUnit.exists_sub_conj_unit F E σ h v hv
  have step := fun k (hk : k < m + 1) (e : Fin k → Fin (m + 1) → Ev F E v) heL he =>
    exists_next (sigR_sigR _ h) (JR_herm v hJ) (fun _ => sigR_mem σ v) hp hpc hpq hq hloc hθ
      (exists_norm v h hθ) hL.1 hL.2.1 (sd_iff v hL) hk (e := e) heL he
  refine ⟨?_, fun x hx hx1 =>
    exists_family (sigR_sigR _ h) (JR_herm v hJ) step hx hx1 m le_rfl⟩
  obtain ⟨y, hy, -, hy1⟩ := step 0 (Nat.succ_pos m) Fin.elim0 (fun i => i.elim0)
    (fun i => i.elim0)
  exact ⟨y, hy, hy1⟩
end GlobalTheory.UnramSelfDual
