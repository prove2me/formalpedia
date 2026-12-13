-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:35.426213+00:00
-- url     : https://prove2.me/submissions/f5af9050-036a-4f87-bf54-1f448dd04b9e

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_73_p0 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 39948863 54130780) (.lf 39948863 54130780)) (.spC (.lf 39948863 53876951) (.lf 39948863 53876951))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p1 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35457999 47609434) (.lf 39987875 53701337)) (.spT (.lf 35319033 47352554) (.lf 40007401 53603710))) (.spC (.spT (.lf 35336296 47251748) (.lf 40026954 53505960)) (.spT (.lf 35353558 47150923) (.lf 40046508 53408190)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p2 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35370812 47049898) (.lf 40066053 53310218)) (.spT (.lf 35405354 46965530) (.lf 40105180 53231964))) (.spC (.spT (.lf 35405354 46848034) (.lf 40105180 53114469)) (.spT (.lf 35439964 46763502) (.lf 40144384 53036062)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p3 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35474539 46757573) (.lf 40183549 52957769)) (.spT (.lf 35509182 46673035) (.lf 40222791 52879286))) (.spC (.spT (.lf 35526538 46591441) (.lf 40242450 52800726)) (.spT (.lf 35578604 46582418) (.lf 40301427 52722089)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p4 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35576986 46503502) (.lf 40299595 52642894)) (.spT (.lf 35629152 46435410) (.lf 40358685 52583803))) (.spC (.spT (.lf 35663963 46370274) (.lf 40398117 52524675)) (.spT (.lf 35698808 46206340) (.lf 40437588 52445733)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p5 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35592843 46078588) (.lf 40496745 52406205)) (.spT (.lf 35706791 46092228) (.lf 40536312 52346854))) (.spC (.spT (.lf 35741686 46026688) (.lf 40575928 52287427)) (.spT (.lf 35714727 45958012) (.lf 40635423 52227931)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p6 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35750017 45911888) (.lf 40675575 52188002)) (.spT (.lf 35881997 45843044) (.lf 40735216 52128361))) (.spC (.spT (.lf 35917064 45797063) (.lf 40775026 52088522)) (.spT (.lf 35969728 45747980) (.lf 40834813 52048664)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_73_p7 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35942478 45698913) (.lf 40894552 52008815)) (.spT (.lf 35995154 45649710) (.lf 40954486 51968859))) (.spC (.spT (.lf 36047932 45600430) (.lf 41014536 51928845)) (.spT (.lf 36100763 45551083) (.lf 41074646 51888772)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_73 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39948863 54130780) (.lf 39948863 54130780)) (.spC (.lf 39948863 53876951) (.lf 39948863 53876951))) (.spC (.spC (.spT (.lf 35457999 47609434) (.lf 39987875 53701337)) (.spT (.lf 35319033 47352554) (.lf 40007401 53603710))) (.spC (.spT (.lf 35336296 47251748) (.lf 40026954 53505960)) (.spT (.lf 35353558 47150923) (.lf 40046508 53408190))))) (.spC (.spC (.spC (.spT (.lf 35370812 47049898) (.lf 40066053 53310218)) (.spT (.lf 35405354 46965530) (.lf 40105180 53231964))) (.spC (.spT (.lf 35405354 46848034) (.lf 40105180 53114469)) (.spT (.lf 35439964 46763502) (.lf 40144384 53036062)))) (.spC (.spC (.spT (.lf 35474539 46757573) (.lf 40183549 52957769)) (.spT (.lf 35509182 46673035) (.lf 40222791 52879286))) (.spC (.spT (.lf 35526538 46591441) (.lf 40242450 52800726)) (.spT (.lf 35578604 46582418) (.lf 40301427 52722089)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35576986 46503502) (.lf 40299595 52642894)) (.spT (.lf 35629152 46435410) (.lf 40358685 52583803))) (.spC (.spT (.lf 35663963 46370274) (.lf 40398117 52524675)) (.spT (.lf 35698808 46206340) (.lf 40437588 52445733)))) (.spC (.spC (.spT (.lf 35592843 46078588) (.lf 40496745 52406205)) (.spT (.lf 35706791 46092228) (.lf 40536312 52346854))) (.spC (.spT (.lf 35741686 46026688) (.lf 40575928 52287427)) (.spT (.lf 35714727 45958012) (.lf 40635423 52227931))))) (.spC (.spC (.spC (.spT (.lf 35750017 45911888) (.lf 40675575 52188002)) (.spT (.lf 35881997 45843044) (.lf 40735216 52128361))) (.spC (.spT (.lf 35917064 45797063) (.lf 40775026 52088522)) (.spT (.lf 35969728 45747980) (.lf 40834813 52048664)))) (.spC (.spC (.spT (.lf 35942478 45698913) (.lf 40894552 52008815)) (.spT (.lf 35995154 45649710) (.lf 40954486 51968859))) (.spC (.spT (.lf 36047932 45600430) (.lf 41014536 51928845)) (.spT (.lf 36100763 45551083) (.lf 41074646 51888772))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B9_sub_73_p0 c4_B9_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B9_sub_73_p2 c4_B9_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B9_sub_73_p4 c4_B9_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B9_sub_73_p6 c4_B9_sub_73_p7)))

private theorem c4_B9_sub_74_p0 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58044777 78859789) (.lf 67237389 91204153)) (.spT (.lf 58158257 78638478) (.lf 67368840 91006976))) (.spC (.spT (.lf 58328476 78372044) (.lf 67566017 90776743)) (.spT (.lf 58499694 78170353) (.lf 67764352 90611464)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_74_p1 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 58670475 77934784) (.lf 67962179 90412216)) (.spT (.lf 58842698 77765159) (.lf 68161677 90279217))) (.spC (.spT (.lf 59044468 77889213) (.lf 68395402 90179012)) (.spT (.lf 59246576 77713365) (.lf 68629518 90045231)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_74_p2 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 59477589 77629362) (.lf 68897117 90009313)) (.spT (.lf 59652181 77458194) (.lf 69099359 89874485))) (.spC (.spT (.lf 59914667 77369687) (.lf 69403416 89840613)) (.spT (.lf 59906050 77280865) (.lf 69708858 89806675)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_74_p3 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 60110711 77169395) (.lf 69947010 89737998)) (.spT (.lf 60375387 77114054) (.lf 70254995 89737998))) (.spC (.spT (.lf 60611692 77030273) (.lf 70529969 89703626)) (.spT (.lf 60878704 76974443) (.lf 70840674 89703626)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_74 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 58044777 78859789) (.lf 67237389 91204153)) (.spT (.lf 58158257 78638478) (.lf 67368840 91006976))) (.spC (.spT (.lf 58328476 78372044) (.lf 67566017 90776743)) (.spT (.lf 58499694 78170353) (.lf 67764352 90611464)))) (.spC (.spC (.spT (.lf 58670475 77934784) (.lf 67962179 90412216)) (.spT (.lf 58842698 77765159) (.lf 68161677 90279217))) (.spC (.spT (.lf 59044468 77889213) (.lf 68395402 90179012)) (.spT (.lf 59246576 77713365) (.lf 68629518 90045231))))) (.spC (.spC (.spC (.spT (.lf 59477589 77629362) (.lf 68897117 90009313)) (.spT (.lf 59652181 77458194) (.lf 69099359 89874485))) (.spC (.spT (.lf 59914667 77369687) (.lf 69403416 89840613)) (.spT (.lf 59906050 77280865) (.lf 69708858 89806675)))) (.spC (.spC (.spT (.lf 60110711 77169395) (.lf 69947010 89737998)) (.spT (.lf 60375387 77114054) (.lf 70254995 89737998))) (.spC (.spT (.lf 60611692 77030273) (.lf 70529969 89703626)) (.spT (.lf 60878704 76974443) (.lf 70840674 89703626)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B9_sub_74_p0 c4_B9_sub_74_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B9_sub_74_p2 c4_B9_sub_74_p3))

private theorem c4_B9_sub_75_p0 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103697538 140530496) (.lf 121773256 165265689)) (.spT (.lf 104409188 140002589) (.lf 122608955 164907532))) (.spC (.spT (.lf 105330570 139661544) (.lf 123690945 164786267)) (.spT (.lf 106259958 140293451) (.lf 124782336 164665001)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_75_p1 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 106805216 139554224) (.lf 126000624 164655911)) (.spT (.lf 108350374 139928559) (.lf 127237136 164779562))) (.spC (.spT (.lf 109413726 139809542) (.lf 128485843 164904433)) (.spT (.lf 110087520 139790825) (.lf 129872835 165156613)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_75 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 103697538 140530496) (.lf 121773256 165265689)) (.spT (.lf 104409188 140002589) (.lf 122608955 164907532))) (.spC (.spT (.lf 105330570 139661544) (.lf 123690945 164786267)) (.spT (.lf 106259958 140293451) (.lf 124782336 164665001)))) (.spC (.spC (.spT (.lf 106805216 139554224) (.lf 126000624 164655911)) (.spT (.lf 108350374 139928559) (.lf 127237136 164779562))) (.spC (.spT (.lf 109413726 139809542) (.lf 128485843 164904433)) (.spT (.lf 110087520 139790825) (.lf 129872835 165156613))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B9_sub_75_p0 c4_B9_sub_75_p1)

theorem c4_B9_sub_76 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 194541262 263666678) (.lf 230567421 313202648)) (.spT (.lf 198378367 263835440) (.lf 235115102 313430032))) (.spC (.spT (.lf 202679442 264388808) (.lf 240212672 314120337)) (.spT (.lf 207076826 265452989) (.lf 245424387 315304818)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_77 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 376319193 510374551) (.lf 376319193 510374551)) (.lf 516893184 706828887)) (.spT (.spC (.lf 392682110 513980353) (.lf 392682110 513980353)) (.lf 540622812 711234623))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_78 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 738550495 999923303) (.lf 738550495 999923303)) (.spC (.lf 1007502410 1379017430) (.lf 1007502410 1379017430))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_79 :
    evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1262134203 1749692230) (.lf 1386722558 1933866320)) (.lf 1827952463 2608317746)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39948863 54130780) (.lf 39948863 54130780)) (.spC (.lf 39948863 53876951) (.lf 39948863 53876951))) (.spC (.spC (.spT (.lf 35457999 47609434) (.lf 39987875 53701337)) (.spT (.lf 35319033 47352554) (.lf 40007401 53603710))) (.spC (.spT (.lf 35336296 47251748) (.lf 40026954 53505960)) (.spT (.lf 35353558 47150923) (.lf 40046508 53408190))))) (.spC (.spC (.spC (.spT (.lf 35370812 47049898) (.lf 40066053 53310218)) (.spT (.lf 35405354 46965530) (.lf 40105180 53231964))) (.spC (.spT (.lf 35405354 46848034) (.lf 40105180 53114469)) (.spT (.lf 35439964 46763502) (.lf 40144384 53036062)))) (.spC (.spC (.spT (.lf 35474539 46757573) (.lf 40183549 52957769)) (.spT (.lf 35509182 46673035) (.lf 40222791 52879286))) (.spC (.spT (.lf 35526538 46591441) (.lf 40242450 52800726)) (.spT (.lf 35578604 46582418) (.lf 40301427 52722089)))))) (.spC (.spC (.spC (.spC (.spT (.lf 35576986 46503502) (.lf 40299595 52642894)) (.spT (.lf 35629152 46435410) (.lf 40358685 52583803))) (.spC (.spT (.lf 35663963 46370274) (.lf 40398117 52524675)) (.spT (.lf 35698808 46206340) (.lf 40437588 52445733)))) (.spC (.spC (.spT (.lf 35592843 46078588) (.lf 40496745 52406205)) (.spT (.lf 35706791 46092228) (.lf 40536312 52346854))) (.spC (.spT (.lf 35741686 46026688) (.lf 40575928 52287427)) (.spT (.lf 35714727 45958012) (.lf 40635423 52227931))))) (.spC (.spC (.spC (.spT (.lf 35750017 45911888) (.lf 40675575 52188002)) (.spT (.lf 35881997 45843044) (.lf 40735216 52128361))) (.spC (.spT (.lf 35917064 45797063) (.lf 40775026 52088522)) (.spT (.lf 35969728 45747980) (.lf 40834813 52048664)))) (.spC (.spC (.spT (.lf 35942478 45698913) (.lf 40894552 52008815)) (.spT (.lf 35995154 45649710) (.lf 40954486 51968859))) (.spC (.spT (.lf 36047932 45600430) (.lf 41014536 51928845)) (.spT (.lf 36100763 45551083) (.lf 41074646 51888772))))))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 58044777 78859789) (.lf 67237389 91204153)) (.spT (.lf 58158257 78638478) (.lf 67368840 91006976))) (.spC (.spT (.lf 58328476 78372044) (.lf 67566017 90776743)) (.spT (.lf 58499694 78170353) (.lf 67764352 90611464)))) (.spC (.spC (.spT (.lf 58670475 77934784) (.lf 67962179 90412216)) (.spT (.lf 58842698 77765159) (.lf 68161677 90279217))) (.spC (.spT (.lf 59044468 77889213) (.lf 68395402 90179012)) (.spT (.lf 59246576 77713365) (.lf 68629518 90045231))))) (.spC (.spC (.spC (.spT (.lf 59477589 77629362) (.lf 68897117 90009313)) (.spT (.lf 59652181 77458194) (.lf 69099359 89874485))) (.spC (.spT (.lf 59914667 77369687) (.lf 69403416 89840613)) (.spT (.lf 59906050 77280865) (.lf 69708858 89806675)))) (.spC (.spC (.spT (.lf 60110711 77169395) (.lf 69947010 89737998)) (.spT (.lf 60375387 77114054) (.lf 70254995 89737998))) (.spC (.spT (.lf 60611692 77030273) (.lf 70529969 89703626)) (.spT (.lf 60878704 76974443) (.lf 70840674 89703626)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 103697538 140530496) (.lf 121773256 165265689)) (.spT (.lf 104409188 140002589) (.lf 122608955 164907532))) (.spC (.spT (.lf 105330570 139661544) (.lf 123690945 164786267)) (.spT (.lf 106259958 140293451) (.lf 124782336 164665001)))) (.spC (.spC (.spT (.lf 106805216 139554224) (.lf 126000624 164655911)) (.spT (.lf 108350374 139928559) (.lf 127237136 164779562))) (.spC (.spT (.lf 109413726 139809542) (.lf 128485843 164904433)) (.spT (.lf 110087520 139790825) (.lf 129872835 165156613))))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 194541262 263666678) (.lf 230567421 313202648)) (.spT (.lf 198378367 263835440) (.lf 235115102 313430032))) (.spC (.spT (.lf 202679442 264388808) (.lf 240212672 314120337)) (.spT (.lf 207076826 265452989) (.lf 245424387 315304818)))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 376319193 510374551) (.lf 376319193 510374551)) (.lf 516893184 706828887)) (.spT (.spC (.lf 392682110 513980353) (.lf 392682110 513980353)) (.lf 540622812 711234623))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.lf 738550495 999923303) (.lf 738550495 999923303)) (.spC (.lf 1007502410 1379017430) (.lf 1007502410 1379017430))) = true) ∧
    (evalC4Tree fn4_B9_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.lf 1262134203 1749692230) (.lf 1386722558 1933866320)) (.lf 1827952463 2608317746)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B9_sub_73, c4_B9_sub_74, c4_B9_sub_75, c4_B9_sub_76, c4_B9_sub_77, c4_B9_sub_78, c4_B9_sub_79, c4_B9_bot_s1_3⟩
