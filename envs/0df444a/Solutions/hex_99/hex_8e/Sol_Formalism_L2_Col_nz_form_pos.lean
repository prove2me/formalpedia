-- Prove2me | solution 1 for Formalism.L2.Col.nz_form_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:57:54.750222+00:00
-- url     : https://prove2.me/submissions/1577f124-6743-4fdc-b9c0-4b0fc37a4e92

import Mathlib
import Definitions.hex_c7.hex_1e.Def_Formalism_LocalToGlobal_Columns_RowFormsRank
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Definitions.hex_00.hex_61.Def_Formalism_LocalToGlobal_Columns_RowFormsNZc
import Definitions.hex_a8.hex_46.Def_Formalism_LocalToGlobal_Columns_RowFormsNZw
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Theorems.hex_0a.hex_33.Thm_Formalism_L2_Col_GSD_finrank_pos_iff
import Theorems.hex_aa.hex_1a.Thm_Formalism_L2_Col_LevFam_mem_at
import Theorems.hex_2d.hex_05.Thm_Formalism_L2_Col_nz_stab_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {n : ℕ} [NeZero n] {SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution (C : CoefPk X n (DecoSet X.E n ∅ SG)) (Λ : LevFam X.E X.K n SG) (hOk : (formGSD C Λ).Ok) (hX : X.Ok)
    (pos : Equiv.Perm (Fin n)) {r : ℕ} (bl : List ℕ) (i0 : Fin n) (hi : i0.val < r)
    (w1 w2 : SG) (hne : w2 ≠ w1) {g1 g2 : ℕ} (hg1 : g1.Prime) (hg2 : g2.Prime)
    (hgw1 : (g1 : 𝓞 X.E) ∈ w1.1.asIdeal) (hgw2 : (g2 : 𝓞 X.E) ∈ w2.1.asIdeal) (hb1 : 2 * X.f + 1 < g1)
    (hb2 : 2 * X.f + 1 < g2) (hΛ2 : (Λ w2).H ≤ uniUT n _ r bl) (hΛ1 : (Λ w1).H ≤ blockUT n _ r bl)
    (v : C.V) (hv : v ≠ 0)
    (hrho : ∀ (s : Equiv.Perm (Fin n)) (γ : UF X.E n), (∀ b : Fin n, b.val < r → s b = b) →
      (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) → ufGL X.E n γ = permGL X.E (pos * s * pos⁻¹) → C.rho γ v = v)
    (hchr : ∀ (s : Equiv.Perm (Fin n)) (h : ↥Λ.grp), (∀ b : Fin n, b.val < r → s b = b) →
      (∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) → (∀ w, h.1 w = permGL _ s) → Λ.chr h = 1) :
    0 < finrank X.K (formGSD C Λ).EqFun := by
  refine (GSD.finrank_pos_iff hOk).mpr ⟨nzPt (nzFr pos i0 hi w1), v, hv, fun g hg => ?_⟩
  obtain ⟨s, hfix, hco, hγ, hh⟩ := nz_stab_perm hX pos bl i0 hi w1 w2 hne hg1 hg2 hgw1 hgw2 hb1 hb2 g.1 g.2.1
    (hΛ2 (Λ.mem_at g.2 w2)) (hΛ1 (Λ.mem_at g.2 w1)) hg
  show ((Λ.chr g.2 : X.Kˣ) : X.K) • C.rho g.1 v = v
  rw [hchr s g.2 hfix hco hh, hrho s g.1 hfix hco hγ, Units.val_one, one_smul]
end Formalism.L2.Col
