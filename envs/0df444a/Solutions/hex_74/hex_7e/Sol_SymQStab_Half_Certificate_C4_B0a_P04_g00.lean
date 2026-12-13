-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:15:23.597434+00:00
-- url     : https://prove2.me/submissions/9d71c221-7ec6-4718-a5f8-265a91633c39

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0a_sub_69_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11959711 11959711) (.lf 14522517 14522517)) (.spT (.lf 11935666 11935666) (.lf 14499823 14499823))) (.spC (.spT (.lf 17085323 17085323) (.lf 18320095 18413109)) (.spT (.lf 17063979 17063979) (.lf 18302222 18395235)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11911754 11911754) (.lf 14477259 14477259)) (.spT (.lf 11887973 11887973) (.lf 14454825 14454825))) (.spC (.spT (.lf 17042764 17042764) (.lf 18279381 18364713)) (.spT (.lf 17021677 17021677) (.lf 18261522 18346853)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23483338 23483338) (.lf 28610301 28610301)) (.spT (.lf 23447651 23447651) (.lf 28580008 28580008))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11864322 11864322) (.lf 14432520 14432520)) (.spT (.lf 11840801 11840801) (.lf 14410342 14410342))) (.spC (.spT (.lf 17000717 17000717) (.lf 18243714 18329148)) (.spT (.lf 16979883 16979883) (.lf 18217003 18302437)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11817408 11817408) (.lf 14388291 14388291)) (.spT (.lf 11794142 11794142) (.lf 14366366 14366366))) (.spC (.spT (.lf 16959174 16959174) (.lf 18199196 18284608)) (.spT (.lf 16938589 16938589) (.lf 18181432 18266844)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23412458 23412458) (.lf 28550196 28550196)) (.spT (.lf 23377751 23377751) (.lf 28520858 28520858))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11771002 11771002) (.lf 14344565 14344565)) (.spT (.lf 11747987 11747987) (.lf 14322887 14322887))) (.spC (.spT (.lf 16918128 16918128) (.lf 18160889 18246366)) (.spT (.lf 16897788 16897788) (.lf 18143179 18228657)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11725096 11725096) (.lf 14301332 14301332)) (.spT (.lf 11702329 11702329) (.lf 14279899 14279899))) (.spC (.spT (.lf 16877569 16877569) (.lf 18125427 18219716)) (.spT (.lf 16857470 16857470) (.lf 18107761 18193217)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23343522 23343522) (.lf 28491986 28491986)) (.spT (.lf 23309763 23309763) (.lf 28463571 28463571))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11679683 11679683) (.lf 14258586 14258586)) (.spT (.lf 11657159 11657159) (.lf 14237393 14237393))) (.spC (.spT (.lf 16837490 16837490) (.lf 18084231 18177451)) (.spT (.lf 16817628 16817628) (.lf 18057805 18151025)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11634754 11634754) (.lf 14216319 14216319)) (.spT (.lf 11612469 11612469) (.lf 14195362 14195362))) (.spC (.spT (.lf 16797883 16797883) (.lf 18040102 18133281)) (.spT (.lf 16778254 16778254) (.lf 18022527 18115707)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_69_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23276467 23276467) (.lf 28435606 28435606)) (.spT (.lf 23243626 23243626) (.lf 28408084 28408084))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_69 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11959711 11959711) (.lf 14522517 14522517)) (.spT (.lf 11935666 11935666) (.lf 14499823 14499823))) (.spC (.spT (.lf 17085323 17085323) (.lf 18320095 18413109)) (.spT (.lf 17063979 17063979) (.lf 18302222 18395235)))) (.spT (.spC (.spT (.lf 11911754 11911754) (.lf 14477259 14477259)) (.spT (.lf 11887973 11887973) (.lf 14454825 14454825))) (.spC (.spT (.lf 17042764 17042764) (.lf 18279381 18364713)) (.spT (.lf 17021677 17021677) (.lf 18261522 18346853))))) (.spC (.spT (.lf 23483338 23483338) (.lf 28610301 28610301)) (.spT (.lf 23447651 23447651) (.lf 28580008 28580008)))) (.spT (.spC (.spT (.spC (.spT (.lf 11864322 11864322) (.lf 14432520 14432520)) (.spT (.lf 11840801 11840801) (.lf 14410342 14410342))) (.spC (.spT (.lf 17000717 17000717) (.lf 18243714 18329148)) (.spT (.lf 16979883 16979883) (.lf 18217003 18302437)))) (.spT (.spC (.spT (.lf 11817408 11817408) (.lf 14388291 14388291)) (.spT (.lf 11794142 11794142) (.lf 14366366 14366366))) (.spC (.spT (.lf 16959174 16959174) (.lf 18199196 18284608)) (.spT (.lf 16938589 16938589) (.lf 18181432 18266844))))) (.spC (.spT (.lf 23412458 23412458) (.lf 28550196 28550196)) (.spT (.lf 23377751 23377751) (.lf 28520858 28520858))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11771002 11771002) (.lf 14344565 14344565)) (.spT (.lf 11747987 11747987) (.lf 14322887 14322887))) (.spC (.spT (.lf 16918128 16918128) (.lf 18160889 18246366)) (.spT (.lf 16897788 16897788) (.lf 18143179 18228657)))) (.spT (.spC (.spT (.lf 11725096 11725096) (.lf 14301332 14301332)) (.spT (.lf 11702329 11702329) (.lf 14279899 14279899))) (.spC (.spT (.lf 16877569 16877569) (.lf 18125427 18219716)) (.spT (.lf 16857470 16857470) (.lf 18107761 18193217))))) (.spC (.spT (.lf 23343522 23343522) (.lf 28491986 28491986)) (.spT (.lf 23309763 23309763) (.lf 28463571 28463571)))) (.spT (.spC (.spT (.spC (.spT (.lf 11679683 11679683) (.lf 14258586 14258586)) (.spT (.lf 11657159 11657159) (.lf 14237393 14237393))) (.spC (.spT (.lf 16837490 16837490) (.lf 18084231 18177451)) (.spT (.lf 16817628 16817628) (.lf 18057805 18151025)))) (.spT (.spC (.spT (.lf 11634754 11634754) (.lf 14216319 14216319)) (.spT (.lf 11612469 11612469) (.lf 14195362 14195362))) (.spC (.spT (.lf 16797883 16797883) (.lf 18040102 18133281)) (.spT (.lf 16778254 16778254) (.lf 18022527 18115707))))) (.spC (.spT (.lf 23276467 23276467) (.lf 28435606 28435606)) (.spT (.lf 23243626 23243626) (.lf 28408084 28408084)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211090094023504074286802403328, 0, true⟩) (by decide +kernel) c4_B0a_sub_69_p0 c4_B0a_sub_69_p1) c4_B0a_sub_69_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211128779649731742420393000960, 0, true⟩) (by decide +kernel) c4_B0a_sub_69_p3 c4_B0a_sub_69_p4) c4_B0a_sub_69_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211167465275959410553983598592, 0, true⟩) (by decide +kernel) c4_B0a_sub_69_p6 c4_B0a_sub_69_p7) c4_B0a_sub_69_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211206150902187078687574196224, 0, true⟩) (by decide +kernel) c4_B0a_sub_69_p9 c4_B0a_sub_69_p10) c4_B0a_sub_69_p11)))

private theorem c4_B0a_sub_70_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11590302 11590302) (.lf 14174522 14174522)) (.spT (.lf 11568253 11568253) (.lf 14153797 14153797))) (.spC (.spT (.lf 16758741 16758741) (.lf 18002039 18086503)) (.spT (.lf 16739342 16739342) (.lf 17984510 18077738)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11546319 11546319) (.lf 14133188 14133188)) (.spT (.lf 11524502 11524502) (.lf 14112692 14112692))) (.spC (.spT (.lf 16720056 16720056) (.lf 17974553 18061397)) (.spT (.lf 16700883 16700883) (.lf 17948236 18035080)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23211233 23211233) (.lf 28380997 28380997)) (.spT (.lf 23179279 23179279) (.lf 28354338 28354338))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11502798 11502798) (.lf 14092310 14092310)) (.spT (.lf 11481209 11481209) (.lf 14072039 14072039))) (.spC (.spT (.lf 16681821 16681821) (.lf 17933605 18019221)) (.spT (.lf 16662870 16662870) (.lf 17916109 18001724)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11459732 11459732) (.lf 14051880 14051880)) (.spT (.lf 11438367 11438367) (.lf 14031832 14031832))) (.spC (.spT (.lf 16644029 16644029) (.lf 17898591 17984167)) (.spT (.lf 16625296 16625296) (.lf 17881138 17966714)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23147759 23147759) (.lf 28328101 28328101)) (.spT (.lf 23116665 23116665) (.lf 28302278 28302278))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11417113 11417113) (.lf 14011893 14011893)) (.spT (.lf 11395970 11395970) (.lf 13992062 13992062))) (.spC (.spT (.lf 16606672 16606672) (.lf 17860575 17946246)) (.spT (.lf 16588155 16588155) (.lf 17843167 17928838)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11374935 11374935) (.lf 13972340 13972340)) (.spT (.lf 11354009 11354009) (.lf 13952724 13952724))) (.spC (.spT (.lf 16569745 16569745) (.lf 17825738 17911369)) (.spT (.lf 16551440 16551440) (.lf 17808372 17894004)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23085991 23085991) (.lf 28276863 28276863)) (.spT (.lf 23055729 23055729) (.lf 28251849 28251849))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11333191 11333191) (.lf 13933215 13933215)) (.spT (.lf 11312479 11312479) (.lf 13913811 13913811))) (.spC (.spT (.lf 16533239 16533239) (.lf 17790935 17876644)) (.spT (.lf 16515143 16515143) (.lf 17773612 17859320)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11291874 11291874) (.lf 13894512 13894512)) (.spT (.lf 11271373 11271373) (.lf 13875316 13875316))) (.spC (.spT (.lf 16497150 16497150) (.lf 17754840 17841868)) (.spT (.lf 16479259 16479259) (.lf 17737501 17824529)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_70_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23025874 23025874) (.lf 28227230 28227230)) (.spT (.lf 22996419 22996419) (.lf 28203000 28203000))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_70 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11590302 11590302) (.lf 14174522 14174522)) (.spT (.lf 11568253 11568253) (.lf 14153797 14153797))) (.spC (.spT (.lf 16758741 16758741) (.lf 18002039 18086503)) (.spT (.lf 16739342 16739342) (.lf 17984510 18077738)))) (.spT (.spC (.spT (.lf 11546319 11546319) (.lf 14133188 14133188)) (.spT (.lf 11524502 11524502) (.lf 14112692 14112692))) (.spC (.spT (.lf 16720056 16720056) (.lf 17974553 18061397)) (.spT (.lf 16700883 16700883) (.lf 17948236 18035080))))) (.spC (.spT (.lf 23211233 23211233) (.lf 28380997 28380997)) (.spT (.lf 23179279 23179279) (.lf 28354338 28354338)))) (.spT (.spC (.spT (.spC (.spT (.lf 11502798 11502798) (.lf 14092310 14092310)) (.spT (.lf 11481209 11481209) (.lf 14072039 14072039))) (.spC (.spT (.lf 16681821 16681821) (.lf 17933605 18019221)) (.spT (.lf 16662870 16662870) (.lf 17916109 18001724)))) (.spT (.spC (.spT (.lf 11459732 11459732) (.lf 14051880 14051880)) (.spT (.lf 11438367 11438367) (.lf 14031832 14031832))) (.spC (.spT (.lf 16644029 16644029) (.lf 17898591 17984167)) (.spT (.lf 16625296 16625296) (.lf 17881138 17966714))))) (.spC (.spT (.lf 23147759 23147759) (.lf 28328101 28328101)) (.spT (.lf 23116665 23116665) (.lf 28302278 28302278))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11417113 11417113) (.lf 14011893 14011893)) (.spT (.lf 11395970 11395970) (.lf 13992062 13992062))) (.spC (.spT (.lf 16606672 16606672) (.lf 17860575 17946246)) (.spT (.lf 16588155 16588155) (.lf 17843167 17928838)))) (.spT (.spC (.spT (.lf 11374935 11374935) (.lf 13972340 13972340)) (.spT (.lf 11354009 11354009) (.lf 13952724 13952724))) (.spC (.spT (.lf 16569745 16569745) (.lf 17825738 17911369)) (.spT (.lf 16551440 16551440) (.lf 17808372 17894004))))) (.spC (.spT (.lf 23085991 23085991) (.lf 28276863 28276863)) (.spT (.lf 23055729 23055729) (.lf 28251849 28251849)))) (.spT (.spC (.spT (.spC (.spT (.lf 11333191 11333191) (.lf 13933215 13933215)) (.spT (.lf 11312479 11312479) (.lf 13913811 13913811))) (.spC (.spT (.lf 16533239 16533239) (.lf 17790935 17876644)) (.spT (.lf 16515143 16515143) (.lf 17773612 17859320)))) (.spT (.spC (.spT (.lf 11291874 11291874) (.lf 13894512 13894512)) (.spT (.lf 11271373 11271373) (.lf 13875316 13875316))) (.spC (.spT (.lf 16497150 16497150) (.lf 17754840 17841868)) (.spT (.lf 16479259 16479259) (.lf 17737501 17824529))))) (.spC (.spT (.lf 23025874 23025874) (.lf 28227230 28227230)) (.spT (.lf 22996419 22996419) (.lf 28203000 28203000)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211244836528414746821164793856, 0, true⟩) (by decide +kernel) c4_B0a_sub_70_p0 c4_B0a_sub_70_p1) c4_B0a_sub_70_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211283522154642414954755391488, 0, true⟩) (by decide +kernel) c4_B0a_sub_70_p3 c4_B0a_sub_70_p4) c4_B0a_sub_70_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211322207780870083088345989120, 0, true⟩) (by decide +kernel) c4_B0a_sub_70_p6 c4_B0a_sub_70_p7) c4_B0a_sub_70_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211360893407097751221936586752, 0, true⟩) (by decide +kernel) c4_B0a_sub_70_p9 c4_B0a_sub_70_p10) c4_B0a_sub_70_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11959711 11959711) (.lf 14522517 14522517)) (.spT (.lf 11935666 11935666) (.lf 14499823 14499823))) (.spC (.spT (.lf 17085323 17085323) (.lf 18320095 18413109)) (.spT (.lf 17063979 17063979) (.lf 18302222 18395235)))) (.spT (.spC (.spT (.lf 11911754 11911754) (.lf 14477259 14477259)) (.spT (.lf 11887973 11887973) (.lf 14454825 14454825))) (.spC (.spT (.lf 17042764 17042764) (.lf 18279381 18364713)) (.spT (.lf 17021677 17021677) (.lf 18261522 18346853))))) (.spC (.spT (.lf 23483338 23483338) (.lf 28610301 28610301)) (.spT (.lf 23447651 23447651) (.lf 28580008 28580008)))) (.spT (.spC (.spT (.spC (.spT (.lf 11864322 11864322) (.lf 14432520 14432520)) (.spT (.lf 11840801 11840801) (.lf 14410342 14410342))) (.spC (.spT (.lf 17000717 17000717) (.lf 18243714 18329148)) (.spT (.lf 16979883 16979883) (.lf 18217003 18302437)))) (.spT (.spC (.spT (.lf 11817408 11817408) (.lf 14388291 14388291)) (.spT (.lf 11794142 11794142) (.lf 14366366 14366366))) (.spC (.spT (.lf 16959174 16959174) (.lf 18199196 18284608)) (.spT (.lf 16938589 16938589) (.lf 18181432 18266844))))) (.spC (.spT (.lf 23412458 23412458) (.lf 28550196 28550196)) (.spT (.lf 23377751 23377751) (.lf 28520858 28520858))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11771002 11771002) (.lf 14344565 14344565)) (.spT (.lf 11747987 11747987) (.lf 14322887 14322887))) (.spC (.spT (.lf 16918128 16918128) (.lf 18160889 18246366)) (.spT (.lf 16897788 16897788) (.lf 18143179 18228657)))) (.spT (.spC (.spT (.lf 11725096 11725096) (.lf 14301332 14301332)) (.spT (.lf 11702329 11702329) (.lf 14279899 14279899))) (.spC (.spT (.lf 16877569 16877569) (.lf 18125427 18219716)) (.spT (.lf 16857470 16857470) (.lf 18107761 18193217))))) (.spC (.spT (.lf 23343522 23343522) (.lf 28491986 28491986)) (.spT (.lf 23309763 23309763) (.lf 28463571 28463571)))) (.spT (.spC (.spT (.spC (.spT (.lf 11679683 11679683) (.lf 14258586 14258586)) (.spT (.lf 11657159 11657159) (.lf 14237393 14237393))) (.spC (.spT (.lf 16837490 16837490) (.lf 18084231 18177451)) (.spT (.lf 16817628 16817628) (.lf 18057805 18151025)))) (.spT (.spC (.spT (.lf 11634754 11634754) (.lf 14216319 14216319)) (.spT (.lf 11612469 11612469) (.lf 14195362 14195362))) (.spC (.spT (.lf 16797883 16797883) (.lf 18040102 18133281)) (.spT (.lf 16778254 16778254) (.lf 18022527 18115707))))) (.spC (.spT (.lf 23276467 23276467) (.lf 28435606 28435606)) (.spT (.lf 23243626 23243626) (.lf 28408084 28408084)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11590302 11590302) (.lf 14174522 14174522)) (.spT (.lf 11568253 11568253) (.lf 14153797 14153797))) (.spC (.spT (.lf 16758741 16758741) (.lf 18002039 18086503)) (.spT (.lf 16739342 16739342) (.lf 17984510 18077738)))) (.spT (.spC (.spT (.lf 11546319 11546319) (.lf 14133188 14133188)) (.spT (.lf 11524502 11524502) (.lf 14112692 14112692))) (.spC (.spT (.lf 16720056 16720056) (.lf 17974553 18061397)) (.spT (.lf 16700883 16700883) (.lf 17948236 18035080))))) (.spC (.spT (.lf 23211233 23211233) (.lf 28380997 28380997)) (.spT (.lf 23179279 23179279) (.lf 28354338 28354338)))) (.spT (.spC (.spT (.spC (.spT (.lf 11502798 11502798) (.lf 14092310 14092310)) (.spT (.lf 11481209 11481209) (.lf 14072039 14072039))) (.spC (.spT (.lf 16681821 16681821) (.lf 17933605 18019221)) (.spT (.lf 16662870 16662870) (.lf 17916109 18001724)))) (.spT (.spC (.spT (.lf 11459732 11459732) (.lf 14051880 14051880)) (.spT (.lf 11438367 11438367) (.lf 14031832 14031832))) (.spC (.spT (.lf 16644029 16644029) (.lf 17898591 17984167)) (.spT (.lf 16625296 16625296) (.lf 17881138 17966714))))) (.spC (.spT (.lf 23147759 23147759) (.lf 28328101 28328101)) (.spT (.lf 23116665 23116665) (.lf 28302278 28302278))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11417113 11417113) (.lf 14011893 14011893)) (.spT (.lf 11395970 11395970) (.lf 13992062 13992062))) (.spC (.spT (.lf 16606672 16606672) (.lf 17860575 17946246)) (.spT (.lf 16588155 16588155) (.lf 17843167 17928838)))) (.spT (.spC (.spT (.lf 11374935 11374935) (.lf 13972340 13972340)) (.spT (.lf 11354009 11354009) (.lf 13952724 13952724))) (.spC (.spT (.lf 16569745 16569745) (.lf 17825738 17911369)) (.spT (.lf 16551440 16551440) (.lf 17808372 17894004))))) (.spC (.spT (.lf 23085991 23085991) (.lf 28276863 28276863)) (.spT (.lf 23055729 23055729) (.lf 28251849 28251849)))) (.spT (.spC (.spT (.spC (.spT (.lf 11333191 11333191) (.lf 13933215 13933215)) (.spT (.lf 11312479 11312479) (.lf 13913811 13913811))) (.spC (.spT (.lf 16533239 16533239) (.lf 17790935 17876644)) (.spT (.lf 16515143 16515143) (.lf 17773612 17859320)))) (.spT (.spC (.spT (.lf 11291874 11291874) (.lf 13894512 13894512)) (.spT (.lf 11271373 11271373) (.lf 13875316 13875316))) (.spC (.spT (.lf 16497150 16497150) (.lf 17754840 17841868)) (.spT (.lf 16479259 16479259) (.lf 17737501 17824529))))) (.spC (.spT (.lf 23025874 23025874) (.lf 28227230 28227230)) (.spT (.lf 22996419 22996419) (.lf 28203000 28203000)))))) = true) :=
  ⟨c4_B0a_sub_69, c4_B0a_sub_70⟩
