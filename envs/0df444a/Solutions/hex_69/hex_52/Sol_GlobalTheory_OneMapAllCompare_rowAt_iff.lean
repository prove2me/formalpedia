-- Prove2me | solution 1 for GlobalTheory.OneMapAllCompare.rowAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:26:31.579254+00:00
-- url     : https://prove2.me/submissions/5731ded0-30a5-4f35-8dec-e137dc295e30

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_83.hex_64.Thm_GlobalTheory_OneMapAllCompare_actLaws_congr
import Theorems.hex_a2.hex_29.Thm_GlobalTheory_OneMapAllCompare_actLev_congr
import Theorems.hex_5f.hex_58.Thm_GlobalTheory_OneMapAllCompare_second_level_eq_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapAllCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
theorem solution (i : Fin D.R.m) (hV : T.V ((i : ℕ) + 1) T.toCore.σ₀ = Wc D i) {Tp : Type} [Nonempty Tp] (tup : Tp → T0)
    (cc : (T.U ((i : ℕ) + 1) T.toCore.σ₀).Comp → ℂ) (ph : ℂ) :
    IotaEmbeddingColumns.RowAt T R κ v₀ i hV tup cc ph ↔
      ∃ O : OMDat T.toCore R i Tp tup, Common κ v₀ O cc ph ∧ ∀ t, BAbs O.c' (O.B t) := by
  constructor
  · rintro ⟨c', hle, jL, c0', lev, io, hw, dδ, U₂, dict₂, Cl, fCl, bad, Lh, La, Nc, gam, vol, ep, B, epF, xi, φ, w, thAd, Plc,
      hR, hT, -, -, a1, a2, hbad, hreps, hep, hB, hio, hw', hcov, hcxi, hrow⟩
    have hA : T.Q.l.A = 1 := second_level_eq_one hcov (Classical.arbitrary Tp)
    have hl : ∀ g a, (lev g).1 a - ((fun g => ((lev g).1, (LinearMap.id : (T.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E]
        (T.Q.Dw ((i : ℕ) + 1)).La))) g).1 a ∈ T.Q.l.Mb • (⊤ : Submodule (𝓞 D.host.E) (T.Q.Dw ((i : ℕ) + 1)).La) :=
      fun g a => by simp
    rw [actLev_congr T.Q.c hA hl, actLev_congr c' hA hl] at hrow
    refine ⟨{ c' := c', hle := hle, jL := jL, hV := hV, c0' := c0', lev := fun g => (lev g).1, dδ := dδ, Cl' := Cl, fCl := fCl
              bad := bad, Lh := Lh, La := La, Nc := Nc, gam := gam, vol := vol, ep := ep, B := B, epF := epF, io := io, hw := hw
              φ := φ, w := w, U₂ := U₂, dict₂ := dict₂, xi := xi, thAd := thAd, Plc := Plc },
      ⟨⟨hR, hT, ⟨(actLaws_congr _ hA hl).1 a1, (actLaws_congr _ hA hl).1 a2⟩, fun t => ⟨?_, hbad t⟩, hreps,
        fun t => ⟨hep t, (hB t).1⟩, hio, hw', hcov, hcxi, fun t => ?_⟩, hrow⟩, fun t => (hB t).2⟩
    · obtain ⟨_, _, h, -⟩ := (hT t).reps
      exact Nat.pos_of_ne_zero h.1
    · obtain ⟨_, -, h⟩ := hcxi
      exact (h t).2.1
  · rintro ⟨O, ⟨hp, hrow⟩, hB⟩
    refine ⟨O.c', O.hle, O.jL, O.c0', O.lev2, O.io, O.hw, O.dδ, O.U₂, O.dict₂, O.Cl', O.fCl, O.bad, O.Lh, O.La, O.Nc, O.gam,
      O.vol, O.ep, O.B, O.epF, O.xi, O.φ, O.w, O.thAd, O.Plc, hp.lift, hp.tuple, inferInstance, fun t => ?_, hp.act.1, hp.act.2,
      fun t => (hp.bad t).2, hp.reps, fun t => (hp.ep t).1, fun t => ⟨(hp.ep t).2, hB t⟩, hp.io, hp.w, hp.cov, hp.cxi, hrow⟩
    obtain ⟨_, _, h, -⟩ := (hp.tuple t).reps
    obtain ⟨k, -⟩ := h.2.2.2.2.2.1 1
    exact ⟨k⟩
