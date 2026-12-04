-- Prove2me | solution 1 for GlobalTheory.LKDef.Regroup.mem_range_toCls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:00:56.345335+00:00
-- url     : https://prove2.me/submissions/03481845-6b16-47df-8335-804f4f17ec4b

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_10.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_03.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitFibreSwap
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DformRelEquivalence
import Theorems.hex_cf.hex_51.Thm_GlobalTheory_LKDef_Regroup_dform_rel_equivalence
import Theorems.hex_4c.hex_2d.Thm_GlobalTheory_LKDef_Regroup_minpoly_conj
import Theorems.hex_94.hex_32.Thm_GlobalTheory_LKDef_Regroup_mkPair_rel_conj
import Theorems.hex_8f.hex_46.Thm_GlobalTheory_LKDef_Regroup_transport_sim
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.Regroup
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
variable (G)
variable {G}
namespace GlobalTheory.LKDef.Regroup
theorem _root_.solution
    (hpos : ∀ (B : DForm G) (y : G.Cˣ) (s : ℚ), (y : G.C) * B.β * sh G y = algebraMap ℚ G.C s * B.β → 0 < s)
    (d : DCls G) (hd : Irreducible (Quot.out d).pol) : d ∈ Set.range (toCls G) := by
  obtain ⟨y, s, hs, hβ⟩ : DForm.Rel (DForm.ofDPair (Quot.out d)) (Quot.out (Quot.mk _ (DForm.ofDPair (Quot.out d))
      : DFCls G)) := by
    have h := Quot.eq.1 (Quot.out_eq (Quot.mk DForm.Rel (DForm.ofDPair (Quot.out d))))
    exact dform_rel_equivalence.symm (dform_rel_equivalence.eqvGen_iff.1 h)
  set P := Quot.out d with hP
  set q : DFCls G := Quot.mk _ (DForm.ofDPair P) with hq
  change ((Quot.out q).β : G.C) = algebraMap ℚ G.C s * ((y : G.C) * P.β * sh G y) at hβ
  have hsim : ((y * P.γ * y⁻¹ : G.Cˣ) : G.C) * (Quot.out q).β * sh G ((y * P.γ * y⁻¹ : G.Cˣ) : G.C) =
      algebraMap ℚ G.C (P.c : ℚ) * (Quot.out q).β := by
    rw [hβ]; exact transport_sim _ _ _ _ _ P.sim
  let w : GlobalTheory.LKCx.grp G (Quot.out q).β := ⟨(y * P.γ * y⁻¹, P.c), hsim, hpos _ _ _ hsim⟩
  have hmw : minpoly G.F ((w.1.1 : G.Cˣ) : G.C) = P.pol := by
    show minpoly G.F (((y * P.γ * y⁻¹ : G.Cˣ)) : G.C) = minpoly G.F (P.γ : G.C)
    rw [Units.val_mul, Units.val_mul, minpoly_conj]
  obtain ⟨z, hz⟩ := isConj_iff.1 (Quotient.exact (Quotient.out_eq (ConjClasses.mk w)).symm)
  have hmin : minpoly G.F (((Quotient.out (ConjClasses.mk w)).1.1 : G.Cˣ) : G.C) = P.pol := by
    rw [← hz, ← hmw]
    show minpoly G.F ((((z.1.1 * w.1.1) * z.1.1⁻¹ : G.Cˣ)) : G.C) = _
    rw [Units.val_mul, Units.val_mul, minpoly_conj]
  have hreg : RegAt G ⟨q, ConjClasses.mk w⟩ := by
    unfold RegAt RegIrr; rw [hmin]; exact ⟨P.reg.1, P.reg.2, hd⟩
  refine ⟨⟨⟨q, ConjClasses.mk w⟩, hreg⟩, ?_⟩
  have hw : (minpoly G.F ((w.1.1 : G.Cˣ) : G.C)).natDegree = G.n ∧ (minpoly G.F ((w.1.1 : G.Cˣ) : G.C)).Separable := by
    rw [hmw]; exact P.reg
  have h1 : P.Rel (mkPair (Quot.out q) w hw) := ⟨y, s, hs, hβ, rfl⟩
  have h2 := mkPair_rel_conj (Quot.out q) w z _ hz hw ⟨hreg.1, hreg.2.1⟩
  have h3 := ((DPair.rel_equivalence G).trans h1 h2)
  exact ((DPair.mk_eq_iff _ _).2 ((DPair.rel_equivalence G).symm h3)).trans (Quot.out_eq d)
end GlobalTheory.LKDef.Regroup
