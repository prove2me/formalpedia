-- Prove2me | solution 1 for SmaleNinth.numeric_proxy_cache_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T12:14:04.809051+00:00
-- url     : https://prove2.me/submissions/6eeb1ded-92f7-4f3f-9871-7c7f38885651

-- Adapted from OpenAI's ProxyNumericCache.lean (Apache-2.0).
import Definitions.hex_69.hex_11.Def_OAILP_Compression_ProxyNumericCache
import Theorems.hex_53.hex_07.Thm_OAI_Optimization_LinearProgramming_Compression_normalProxyHeader_generic
import Theorems.hex_20.hex_fc.Thm_OAI_Optimization_LinearProgramming_Compression_MinorProxyCache_fromPositive_framed
import Theorems.hex_78.hex_a1.Thm_OAI_Optimization_LinearProgramming_Compression_fuelValue_addConstant
import Theorems.hex_55.hex_96.Thm_OAI_Optimization_LinearProgramming_Compression_fuelValue_multiplyBySucc
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

open OAI.Optimization.LinearProgramming OAI.Optimization.LinearProgramming.Compression
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Compression.MinorProxyCache

private theorem fuelPolynomial_eval (N : ℕ) :
    manuscriptProxyFuelPolynomial.eval N = manuscriptProxyFuel N := by
  simp only [manuscriptProxyFuelPolynomial, manuscriptProxyFuel, manuscriptProxyFuelFormula,
    proxyRoundingInputFormula, proxyQueryWidthFormula, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X]

private theorem fuelValue_shiftCube (cs : List ℕ) (n : ℕ) :
    parameterCoefficientValue (substituteShiftedCube cs) n = parameterCoefficientValue cs ((n + 1) ^ 3) := by
  induction cs with
  | nil => rfl
  | cons a tail ih =>
    rw [substituteShiftedCube, fuelValue_addConstant, fuelValue_multiplyBySucc,
      fuelValue_multiplyBySucc, fuelValue_multiplyBySucc, ih, fuelValue_cons]
    ring

set_option maxRecDepth 16384 in
private theorem fuelCoefficients_value (n : ℕ) :
    parameterCoefficientValue manuscriptProxyFuelCoefficients n = manuscriptProxyFuel n := by
  rw [manuscriptProxyFuelCoefficients, fuelValue_shiftCube]
  unfold manuscriptProxyFuel manuscriptProxyFuelFormula
  dsimp only
  rw [show (n + 1) ^ 6 = ((n + 1) ^ 3) ^ 2 by ring]
  generalize (n + 1) ^ 3 = u
  simp only [cubicFuelCoefficients, fuelValue_cons, fuelValue_nil, proxyRoundingInputFormula,
    proxyQueryWidthFormula]
  ring

theorem solution {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N g rank : ℕ) (member : Bool) (mag : Fin (g + 1) → K) (positive : ∀ i, 0 < mag i) :
    ∃ t, numericProxyCache.Run (fun _ : K => True)
        (start [N, g, member.toNat, rank] (List.ofFn mag)).memory (numericProxyCacheSteps N g) t ∧
      StableCache t (numericProxyCacheBuffers N g) (g + 1) (manuscriptProxyFuel N)
        (numericCachePrecision N) (tapeMagnitude mag) ∧
      t.index 60 = 0 ∧ t.index 90 = N ∧ t.index 91 = g ∧ t.index 92 = member.toNat ∧
      t.index 93 = rank ∧ ProxyDriverMetadata N g member.toNat rank t := by
  let initial := (start [N, g, member.toNat, rank] (List.ofFn mag)).memory
  have coeff (j : ℕ) : parameterCoefficientValue manuscriptProxyFuelCoefficients j =
      manuscriptProxyFuelPolynomial.eval j :=
    (fuelCoefficients_value j).trans (fuelPolynomial_eval j).symm
  obtain ⟨u, init, header⟩ := normalProxyHeader_generic manuscriptProxyFuelCoefficients
    manuscriptProxyFuelPolynomial coeff N g member.toNat rank initial (fun _ => True)
    rfl rfl rfl rfl (fun _ => True.intro) (fun _ _ => True.intro) (fun _ _ => True.intro)
  have fuel : u.index 1 = manuscriptProxyFuel N :=
    header.cutoff.trans (fuelPolynomial_eval N)
  have protectedEnd : u.index 4 = numericCacheAddressEnd N := by
    simpa [numericCacheAddressEnd, numericCachePrecision, fuelPolynomial_eval]
      using header.protectedEnd
  have stored (i : ℕ) (hi : i < g + 1) : u.data (g + 8 + i) = tapeMagnitude mag i :=
    header.values i (by omega)
  have positiveTape (i : ℕ) (hi : i < g + 1) : 0 < tapeMagnitude mag i := by
    rw [tapeMagnitude, List.getElem?_ofFn, dite_eq_left hi]
    exact positive ⟨i, hi⟩
  obtain ⟨t, run, cache, capacity, frame⟩ := fromPositive_framed (fun _ : K => True) (fun _ => True)
    (g + 1) (manuscriptProxyFuel N) (numericCachePrecision N) (g + 8) (numericCacheAddressEnd N)
    (tapeMagnitude mag) u init.safe_end True.intro header.count fuel header.precision header.base
    protectedEnd stored positiveTape (fun _ _ => True.intro) (fun _ _ => True.intro)
    (by intro; intros; trivial) (fun _ _ => True.intro)
  refine ⟨t, (Fragment.Run.ofBlock init).seq run, cache, capacity.trans header.cacheCounter, ?_, ?_, ?_, ?_, ?_⟩
  · exact (frame.driver 90 (by decide) (by decide)).trans header.dimension
  · exact (frame.driver 91 (by decide) (by decide)).trans header.generators
  · exact (frame.driver 92 (by decide) (by decide)).trans header.membership
  · exact (frame.driver 93 (by decide) (by decide)).trans header.position
  · exact ⟨(frame.driver 102 (by decide) (by decide)).trans header.stableDimension,
      (frame.driver 103 (by decide) (by decide)).trans header.stableGenerators,
      (frame.driver 104 (by decide) (by decide)).trans header.stableMembership,
      (frame.driver 105 (by decide) (by decide)).trans header.stablePosition⟩
