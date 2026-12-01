-- Prove2me | solution 1 for RamanujanPetersson.EtArithA.hcLerayEquiv_comm_arithHc_frobHc
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-11-30T21:41:44.144067+00:00
-- url     : https://prove2.me/submissions/92eae76b-153b-44e3-bd97-85361923970b

import Mathlib
import Definitions.hex_07.hex_5a.Def_RPLib_FX_EtArithA_015

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA

theorem solution
    {Λ : Type u} [CommRing Λ] {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)
    (d0 : CptIso c0 c0) (dd : CptIso d d) (hB : d0.eB = dd.eB) (hg : g ≫ d0.eB.hom = dd.eX.hom ≫ g)
    {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (i : ℕ) (W : WeilSh Λ (cptIsoBC d0 dd.eX hg).eX)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj W.G)) (m : ℕ)
    (x : d.Hc Λ Set.univ (rshriekW (cptIsoBC d0 dd.eX hg) i W).G m) :
    hcLerayEquiv c0 d gZ hP W.G i hF m (arithHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x) =
        arithHc (cptIsoProd d0 dd hB) W (m + i) (hcLerayEquiv c0 d gZ hP W.G i hF m x) ∧
      hcLerayEquiv c0 d gZ hP W.G i hF m (frobHc dd (rshriekW (cptIsoBC d0 dd.eX hg) i W) m x) =
        frobHc (cptIsoProd d0 dd hB) W (m + i) (hcLerayEquiv c0 d gZ hP W.G i hF m x) := by
  exact ⟨hcLerayEquiv_arithHc c0 d d0 dd hB hg gZ hP i W hF m x,
    hcLerayEquiv_frobHc c0 d d0 dd hB hg gZ hP i W hF m x⟩
