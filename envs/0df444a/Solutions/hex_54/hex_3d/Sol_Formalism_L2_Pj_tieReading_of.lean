-- Prove2me | solution 1 for Formalism.L2.Pj.tieReading_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:08:04.854976+00:00
-- url     : https://prove2.me/submissions/31a924f9-a347-4451-8224-39a149928112

import Definitions.hex_c2.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpR
import Definitions.hex_a9.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieReadingOf
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.T0 ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates
variable {D : D7} {T : Top D}
namespace Formalism.L2.Pj
theorem _root_.solution (h : LawsP T) (j : ℕ) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
    (d : ReciprocityTheory.ChartRestriction.G.T0.Data T.Q.c.F (Comp (T.Q.Xo j) T.Q.c) (fun Z => Om Z) (WTZ D.host.E) (fun Z => AC Z))
    (κ : Comp (T.Q.Xo j) T.Q.c → (T.U j T.σ₀).Comp)
    (hall : FnAlgClosed (T.Q.Xo j) T.Q.c → KappaTie j hG κ → KappaOnto h j hG κ → DTie h j hG d →
      NrmTie h j hG d κ →
      ∃ (R : ∀ Z, RdData1 d Z ((T.U j T.σ₀).X (κ Z)))
        (Gen : ∀ Z, Set (Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r))
        (pt : ∀ Z, Frame ((T.U j T.σ₀).X (κ Z)).Ψ D.R.r → (Om Z →+* ℂ)),
        ∀ Z, TieRd1Props h hG d κ Z (R Z) ∧ TieRd2Props d Z (R Z) (Gen Z) (pt Z) ∧ TieRd3Props d Z (R Z) ∧
          TieRd4Props d Z (R Z) (Gen Z)) :
    TieReadingSt h j hG d κ := by
  intro hF hκ hκo hd hn
  obtain ⟨R, Gen, pt, H⟩ := hall hF hκ hκo hd hn
  refine ⟨fun Z =>
    { Rg := (R Z).Rg, w_mem := (R Z).w_mem, rd := (R Z).rd, WE := (R Z).WE, wL_mem := (R Z).wL_mem,
      wt := (R Z).wt, Gen := Gen Z, Gen_sub := (H Z).2.1.1, Gen_dense := (H Z).2.1.2.1, pt := pt Z,
      pt_mem := (H Z).2.1.2.2.1, pt_onto := (H Z).2.1.2.2.2.1, w_nz := (H Z).2.2.1.2, sec := (H Z).1.1,
      inj := (H Z).1.2.1, norm := (H Z).2.1.2.2.2.2.1, ratio_rd := (H Z).2.1.2.2.2.2.2.2.2.2,
      Gen_inv := (H Z).2.1.2.2.2.2.2.1, orbit_inj := (H Z).2.1.2.2.2.2.2.2.1,
      Gen_max := (H Z).2.1.2.2.2.2.2.2.2.1, bir := (H Z).2.2.1.1, coordAt := (H Z).2.2.2 }, ?_, ?_, ?_, ?_⟩
  · intro Z u F hF
    exact (H Z).1.2.2.2.2.1 u F hF
  · intro Z u F he
    exact (H Z).1.2.2.1 u F he
  · intro Z u he
    exact (H Z).1.2.2.2.1 u he
  · intro Z u hu
    exact (H Z).1.2.2.2.2.2 u hu
end Formalism.L2.Pj
